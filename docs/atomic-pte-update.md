# Atomic accessed and dirty bits in S-stage page tables

The project applies [a local patch](../tools/patches/sail-riscv/atomic-pte-update.patch) to
[riscv/sail-riscv at 63268e3e](https://github.com/riscv/sail-riscv/tree/63268e3e764eba0fb5b2ae508a1ef15f25d35b33).
The resulting RV64D model expects MachCSL to interpret a new ArchSem access kind.
The Sail compiler and lean-sail runtime remain unchanged. An interpreter that
treats every `memWrite` as an unconditional store cannot run this model correctly.

## Why the write needs a comparison

[Step 9 of the translation algorithm](https://github.com/riscv/riscv-isa-manual/blob/main/src/priv/supervisor.adoc#L1740-L1766)
compares the full page-table entry (PTE) with memory and updates the accessed
(A) and dirty (D) bits atomically. A mismatch restarts at step 2.
The [unmodified walker](https://github.com/riscv/sail-riscv/blob/63268e3e764eba0fb5b2ae508a1ef15f25d35b33/model/sys/vmem.sail#L90-L119)
can write a word computed from an earlier read. MachCSL interleaves individual
events, including events within a single instruction.

For example, two harts read the writable leaf `0x20001007`. A store first
publishes `0x200010c7`. A load that writes its old result `0x20001047`
would clear D. A similar stale write could restore a removed mapping.
Rechecking permissions alone can also accept a legal mapping of a different
physical page, as discussed in [upstream PR 1860](https://github.com/riscv/sail-riscv/pull/1860#issuecomment-5208827997).

## Division of responsibility

1. Sail checks the leaf, computes the candidate A/D bits and checks whether
   hardware updates are enabled. An S-stage TLB hit that would need a hardware
   update goes through the memory walk. A cached copy cannot supply the
   comparison. Entries that need no update still use the fast path.
2. `cas_pte` checks PMP and PMA for an implicit supervisor store of the entire
   entry. A denied access produces a walk error. An allowed access emits an
   untagged `memWrite` with kind `AK_PTE_CAS expected`. Its address and size
   select the PTE, the payload is the new word, and the 64-bit argument holds
   the original word, zero extended for a 4-byte PTE.
3. [The machine](../MachCSL/Lang.lean) records the hart's most recent implicit
   PTE read and its continuation. On an S-stage walk, the leaf read is the
   last such read before the update. Each `Expr.hart` carries its own restart
   point into `primStep` and takes the resulting point into the next step.
   The checkpoint saves only control flow. The resumed read uses the current
   memory, registers and devices.
4. A conflicting AMO snapshot held by another hart blocks the request.
   Otherwise `pteStep` compares every byte against the top of the store order.
   On success it appends a single store and resumes the Sail success
   continuation. No other hart can step between the comparison and the store.
   The update invalidates other harts' overlapping [LR reservations](lr-sc.md).
   The issuing hart follows the board's same-hart store policy.
5. A mismatch performs no write. The machine resumes the saved read of the
   same address and size in the current state, so the generated walker checks
   the new entry and computes the translation again. Each conflict costs a
   machine step. There is no fuel bound or fairness assumption. The model
   permits starvation under continuing contention.

This operation does not require the guest Zacas instruction extension. The
data access that triggered the update remains a separate event. The machine
uses a TSO-style store order and per-hart views. This change alone establishes
neither conformance to all RVWMO implementations nor the safety of TLB
shootdown or physical frame reuse. The patch targets S-stage translation.
Nested VS/G-stage updates retain the upstream behavior. The project exercises
Sv39, Sv48 and Sv57 on RV64D.

## Reproduce and review

Run the following from the project root in the Sail build environment.

```sh
bash tools/regen_sail_model.sh --check
lake build
lake test
lake build LeanRV64D SailTest
```

The generator verifies both source archives before applying the patch with
GNU patch and zero fuzz. Running it without `--check` replaces the generated
modules. On a model upgrade, review the access-kind classification, full-width
permission checks, the TLB path, and the assumption that no nested translation
intervenes before the CAS. A successful regeneration alone does not verify
that assumption.

[Machine lemmas](../MachCSL/PteAtomic.lean) cover the compare and retry
transitions, retention of disjoint AMO snapshots and preservation of the
memory invariant. The [Iris rule](../MachCSL/WpPteAtomic.lean)
`swp_pte_cas_owned` proves that full ownership of the expected eight bytes
guarantees a match once any conflicting AMO snapshot is released. It returns
the updated bytes and the context token. The companion lemma
`swp_cas_pte_owned` connects the generated helper to this rule and passes
physical access failures to the fault continuation. The private byte-map
walker checks the width, alignment and expected word before accepting a CAS.
Its failure to certify a stale request is distinct from the machine retry.

[The RV64 user walker](../MachCSL/UWalk.lean) proves the result of a walk over
an owned user page table, including invalid entries and denied accesses.
[The combined user-mode proof](../MachCSL/UTranslateWalk.lean) connects a
TLB miss to Sail's `translateAddr`, including faults, A/D write-back and
the TLB fill on success. [The TLB proof](../MachCSL/UTlb.lean) shows that a cached entry requiring a
hardware update takes the same path as a miss (`PagingMode.utlb_translate_rewalk`).
These results concern `runRW` with the specified register and memory assumptions.

For a shared page table, the [read rule](../MachCSL/WpKptRead.lean)
opens the invariant at the read and closes it before checking permissions.
[The checkpoint rules](../MachCSL/WpCheckpoint.lean) track the saved read.
`swpKeep` preserves it through the PMP, PMA and leaf checks. `swpRetry`
provides the resources needed to repeat the read on a mismatch.
[The CAS rule](../MachCSL/WpKptCas.lean) reopens the invariant for the
atomic step. It updates the byte histories on success and returns the
resources for a fresh read on a mismatch. The read rule uses Löb induction
to justify repeated attempts.

[The shared translation theorem](../MachCSL/WpPtWalk.lean)
`PagingMode.swp_translateAddr_kpt` covers permitted supervisor accesses through
a shared Sv39, Sv48 or Sv57 tree with a consistent TLB. The invariant fixes the mapping
and allows concurrent A/D changes. This theorem cannot justify concurrent
remapping. [The owned translation theorem](../MachCSL/WpPtWalkOwned.lean)
`PagingMode.swp_translateAddr_own` handles a path with exclusive ownership of the leaf.

[ArchSem tests](../Tests/ArchSem.lean) check the generated
requests including both the expected and desired words, a cached load followed
by a store, and removal of a mapping before the cached store. The two-hart
lemma `stale_load_after_store` proves that after the store sets D, a stale
load can only resume its saved read without changing memory.
`stale_update_resumes_own_read` checks that the live thread supplies the
continuation even when the shared state holds a different record. These local
results do not constitute an end-to-end proof of the OSTD page-table protocol.

## Proof dependencies

In a Lean file that imports `MachCSL`, the following commands inspect the
dependencies of the different results.

```lean
#print axioms MachCSL.PagingMode.utlb_translate_rewalk
#print axioms MachCSL.PagingMode.uwk_pt_walk
#print axioms MachCSL.PagingMode.utr_translateAddr_cold_ok
#print axioms MachCSL.PagingMode.utr_translateAddr_cold_err
#print axioms MachCSL.stale_pte_restarts
#print axioms MachCSL.swp_pte_cas_owned
#print axioms MachCSL.swp_cas_pte_owned
#print axioms MachCSL.PagingMode.swpRetry_pte_cas
#print axioms MachCSL.PagingMode.swp_translateAddr_kpt
#print axioms MachCSL.PagingMode.swp_translateAddr_own
#print axioms MachCSL.riscvPowerAdequacy
```

With Lean 4.37.1, `PagingMode.utlb_translate_rewalk` depends only on `propext`,
`Classical.choice` and `Quot.sound`. Some bit-vector proofs used by
`PagingMode.uwk_pt_walk`, `swp_cas_pte_owned`, `PagingMode.swp_translateAddr_kpt` and
`PagingMode.swp_translateAddr_own` also use the native checker through `bv_decide`.
The machine retry lemma, the Iris rules and
`riscvPowerAdequacy` still transitively depend on 67 external floating-point
operations from the upstream model. The patch introduces no new Sail
external operations.
