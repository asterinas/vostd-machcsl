# LR/SC in the ArchSem V2 machine

[The board configuration](../model/sail-config-rv64d.json) selects eight-byte
reservation sets, allows different addresses in the same set and preserves
a reservation across same-hart stores and xRET. The following rules describe
this board and the [MachCSL memory model](../MachCSL/TsoMem.lean).

## State and transitions

[The machine](../MachCSL/Lang.lean) starts with every `MState.lr` entry
empty. A successful LR.W or LR.D records the aligned base of the physical
eight-byte set containing the load. A new LR replaces the old entry. Several
harts can hold the same set. The existing `MState.resv` map protects the
interval between the read and write halves of an AMO. Only those snapshots
can block conflicting requests.

| Event | Effect on LR sets |
| --- | --- |
| Ordinary or AMO store, successful implicit PTE update | Clear overlapping sets of other harts, even for a same-value write. |
| DMA write | Clear every overlapping set, including partial overlaps. |
| Successful SC | Publish one store, invalidate other harts' overlapping sets and consume the issuer's set. |
| Failed SC | Clear the issuer's set. Memory, store log and views stay unchanged. |
| Disjoint write | Preserve unrelated sets. |

A normally translated SC reaches `scStep` after the usual access checks.
An unblocked DRAM request succeeds exactly when the hart has a live set
covering the naturally aligned four- or eight-byte write. For example,
LR.W at `p + 4` can authorize SC.W at `p` for eight-byte aligned `p`.
A store from another hart to either word invalidates both possibilities.
This model chooses deterministic success on a match. It models neither
additional spurious failures nor eventual progress of retry loops.

## Sail integration

[The platform hook](../model/PlatformHooks.lean) `match_reservation`
returns `true` to let the generated code issue the physical SC request.
A separate early check could go stale before the write. The ArchSem
`memWrite` event checks and consumes the reservation in the same transition.
An interpreter of the generated code must enforce this protocol. The
generated [RAM handler](../model/Lean_RV64D/LeanRV64D/PhysMemInterface.lean)
turns the write reply into the Boolean returned by `vmem_write`. SC retires
with 0 in its destination on success and 1 on reservation failure.
Translation, alignment and protection faults follow Sail's exception path.

LR records its set at the memory read, so a delayed `load_reservation`
notification cannot resurrect a set invalidated by an intervening write.
The trailing `cancel_reservation` notification also needs no extra step.
Power-on initializes the reservation map directly.

[The installer](../tools/install_model.py) appends a synthetic Boolean
register to the generated register type, preserving the existing register
numbers. Each parked step reads it with an ArchSem tag. `platformRead`
samples `MState.lr` directly, independently of register file contents.
WRS can wake when the set is lost. WFI ignores the sampled bit.

## Proof boundary

[The SC rule](../MachCSL/WpExclCtx.lean) and [user-mode walker](../MachCSL/URunRW.lean)
require the continuation to handle both replies. The walker's oracle
represents interference and its local `rv` hint cannot authorize a store.
The concrete machine decides which reply occurs. These are safety rules
for this machine. A refinement to RVWMO remains outside their scope.

[Machine lemmas](../MachCSL/LRSC.lean) prove the success and failure
conditions, consumption of the set and exclusion of a competing SC.
[Regression tests](../Tests/LRSC.lean) cover the generated instructions and
two-hart memory events, including same-value stores, replacement LR,
wrong-address SC, repeated SC, DMA and page-table writes.
