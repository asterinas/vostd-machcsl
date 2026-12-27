# Proving machine code from an ELF

The [MachCSL binary modules](../MachCSL/Binary/) and
[tactics](../MachCSL/Tactic/) belong to the existing `MachCSL` library.
A client supplies the address layout, the code to follow, the resources
for instruction fetch and data access, and the desired postcondition.
M0 supplies those choices for one linked OSTD kernel.

`File.loadWith` accepts a RAM bank as well as an address mapping. It
checks every loadable segment against the exclusive end of the bank
using natural numbers. [M0.File.loadFor](../M0/Code/Elf.lean) supplies this
bank from a boot configuration. [Image.fits](../M0/Boot/Entry.lean) also
checks the reservations for firmware and the device tree. The same
image can satisfy these checks for several memory sizes.

## From bytes to instructions

The first 51 instructions of M0 run from `_start` up to the first
`SFENCE.VMA`. [M0/Boot/Prefix.lean](../M0/Boot/Prefix.lean) describes this range
without spelling out any instruction words.

```lean
def entryPC : Addr := KA._start
def fencePC : Addr := KA._start + 0xb2

def prefixRows : List Row := rv_rows% KA.snapshot [entryPC, fencePC]
```

The ordinary Lake build uses two checked-in snapshots. Both come from
the same ELF and work without an Asterinas checkout or a local executable.

| File | Scope | Symbol bindings | Ranges | Bytes |
| --- | --- | ---: | ---: | ---: |
| [M0/Code/Image.lean](../M0/Code/Image.lean) | Boot, Rust entry and memory-region publication | 50 | 41 | 9,048 |
| [M0/Code/InitImage.lean](../M0/Code/InitImage.lean) | Later initialization and its callees | 30 | 23 | 5,404 |

Each range stores its starting virtual address, byte count and
little-endian bytes. Multiple functions can use rows from the same
snapshot. Separating later code lets boot modules stay cached when
only later ranges change.

[Image.lean](../Verification/M0/Image.lean) reads the entire ELF at
elaboration time. [Artifact.lean](../Verification/M0/Artifact.lean) builds
the prefix directly from the loaded image and proves the two lists equal.

```lean
def elf : File := binary_file% ".lake/m0/m0.elf"
theorem loadable : elf.load.isSome = true := by decide +kernel
def image : Image := elf.load.get loadable

theorem symbols : image.checkSymbols KA.bindings = true := by decide +kernel

def livePrefix : List Binary.Row := elf_rows% image [KA._start, Bare.fencePC]
theorem live_prefix : livePrefix = Bare.prefixRows := by rfl
```

[`Image.physical?`](../MachCSL/Binary/Text.lean) maps a linked PC to
four file-backed bytes in an executable segment. `Image.decodeAt` uses
this lookup and Sail to return an instruction at an even PC.
[`Row`](../MachCSL/Binary/Decode.lean) stores the four-byte window,
the operation and proofs of the Sail decode equations. A compressed
instruction advances by two bytes and includes a proof of expansion.
Its window can overlap the next one.

| Input | Result | Example |
| --- | --- | --- |
| `elf_rows% image [lo, hi]` | Rows directly from a loaded image | [Entry check](../Verification/M0/Artifact.lean) |
| `rv_row% KA.snapshot [pc]` | One row | [First high-half instruction](../M0/Boot/BootPage.lean) |
| `rv_rows% KA.snapshot [lo, hi]` | Consecutive rows | [Bare prefix](../M0/Boot/Prefix.lean) |
| `rv_code% KA.snapshot [lo, hi, lo2, hi2]` | PC and row pairs in the specified range order | [Copy loop and thunk](../M0/Memory/Copy/Rows.lean) |
| `rv_sites% KA.snapshot [lo, hi]` | M0 parser actions with proofs for the decoded rows | [Parser blocks](../M0/Runtime/Early/EarlySites.lean) |

Each range includes its lower bound and excludes its upper bound. The
elaborator rejects a range ending partway through an instruction. Include
two extra bytes in the snapshot after a final compressed instruction
so the last four-byte lookup succeeds.

## From instructions to an Iris proof

The [supervisor path rule](../MachCSL/Binary/Function.lean) takes a
PC-to-physical-address map and a translation resource. At each step
the proof must match the row to the loaded image, own the corresponding
memory bytes, justify translation of both halfwords and prove execution
of the decoded instruction. [`text_instr`](../MachCSL/Binary/Text.lean)
connects these bytes to the MachCSL fetch rule. `path.append` composes
blocks whose exit and entry states agree.

[`machine_step` and `symexec_until`](../MachCSL/Tactic/SymExec.lean)
operate on an `Executor.Proves` goal. The executor supplies a state
transition and a proof that a successful transition satisfies the path
rule. `machine_step` applies one step. `symexec_until pc` repeats it up
to the requested PC, leaving a remaining suffix available for another
rule. An empty suffix closes when the state matches the postcondition.
A wrong branch target, unsupported operation or missing memory resource
leaves an obligation or causes the proof to fail.

The [M0 executor](../M0/Boot/Executor.lean) handles register operations,
control flow and supported accesses to owned doubleword slots.
[Five initialization blocks](../M0/Boot/PostFdt/PostFdtSegments.lean) use it.
The caller still supplies a path. Loops need invariants or a checked
schedule. The [parser checker](../M0/Runtime/Early/EarlyCheck.lean) handles the
longer device-tree schedules and byte-level accesses separately.

### Preserving live registers across calls

A partial observation may discard information that the next proof needs.
For example, `gp` carries the CPU-local base. To keep it available, use
[`Early.run_preserves`](../M0/Runtime/Early/EarlyPreserve.lean) on an exact result or
`Early.observe_path_live` for an observation. `keeps_replay` lifts one
static block-table check to any schedule over that table. The
[stack-frame rule](../M0/Runtime/Init/KernelInit/Live.lean) carries a predicate on
one register alongside the existing observations without executing
the schedule again. The [processor search](../M0/Runtime/Init/Processors/Execute.lean)
uses it across an aligned copy. Both sides of the copy reuse the same
table certificate.

[`PreservesRegs`](../M0/Boot/Live.lean) composes register equalities across
calls. `Early.replay_preserves` lifts a static check to a list of live
registers. For example, `Early.observe_boot` retains the equality between
`gp` and `__cpu_local_start` while the parser checks selected outputs.
The [CPU ID stores](../M0/Runtime/Init/CpuLocal/Memory.lean) use that equality to
identify the physical slot owned by the bootstrap CPU.

### Taking pages from the remaining RAM

A [cursor](../M0/Memory/Allocator/Cursor.lean) records the next physical address
and an exclusive upper bound. `Cursor.Valid` relates the suffix to
`FreeRAM`. `Cursor.Fits` checks alignment and uses natural numbers for
the end address. `Cursor.Valid.take` separates the exact boot bytes from
the pool. `Cursor.Valid.advance` proves the new suffix is still valid.
The [stage rule](../M0/Memory/FrameMeta/Pages.lean) can prepare this ownership
for a continuation at the same PC. Proving a call to the allocator
also requires checking the executed instructions and the updated cursor.

## Layout and relocation

The [layout record](../M0/Layout/KernelLayout.lean) distinguishes link-time
virtual addresses from the physical addresses used by the early stack
and page tables. `KernelLayout.Valid` constrains the boot mapping, the
order and alignment of the tables, stack and BSS, the reserved global
slots and the range of key entry points. `KernelLayout.matchesImage`
checks the entry, segment ranges, physical translations of selected
functions and the zero-fill range. The proof of `KernelLayout.zero`
also requires disjoint load segments. Each function states additional
conditions on its fetch windows, data ranges and register inputs.
Iris separating conjunction keeps simultaneously owned writable
ranges disjoint.

[`KA.linked`](../M0/Code/Linked.lean) supplies the layout from the recorded
ELF symbols. For example, the aligned copy loop is selected by offsets
inside the implementation of `memcpy`. The thunk can have its own
address.

```lean
def loadAt (l : KernelLayout) : Switch.Code :=
  rv_reloc% KA.snapshot (KA.memcpyImpl => l.memcpyImpl) [0x90, 0x94]
```

The left side selects bytes to decode. The right side supplies the PC
used in the proof. The first row is placed at `l.memcpyImpl + 0x90`.
The instantiated proof still needs matching bytes and ownership at the
destination. The tactic cannot turn stale code into a valid proof for
a new ELF.

| Reusable theorem | What can vary | What the caller checks |
| --- | --- | --- |
| [`Bss.Links.toRust`](../M0/Boot/Paging/BssPath.lean) | High entry, BSS bounds, old bytes, `gp` target and Rust entry | Layout, initial AUIPC value, four AUIPC/ADDI targets and final jump |
| [`Copy.memcpy_at`](../M0/Memory/Copy/Proof.lean) | Thunk and body locations, source, destination, payload and length | Thunk target, alignment, size and exclusive ownership |
| [`Regions.Fill.loop`](../M0/Memory/Regions/Loop.lean) | Loop base, buffer and positive record count | Mapped range and register bounds. Seven padding bytes per record stay unchanged. |
| [`Mapped.Call.invoke`](../M0/Boot/Call.lean) | Caller, callee and both immediate fields | Encoded AUIPC/JALR pair and exact target after clearing bit zero |
| [`Mapped.Prologue.enter`](../M0/Boot/Prologue.lean) | Function and stack addresses, frame size and saved registers | Decoded frame adjustment, store offsets and frame bounds |
| [`KernelInit.enterAt`](../M0/Runtime/Init/KernelInit/Path.lean) | Three calls, their code bases and the stack | The three pairs resolve and the saved frame layout fits |
| [`CpuLocal.locate`](../M0/Runtime/Init/CpuLocal/Address.lean) | Instruction placement, CPU-local symbols and live `gp` | Both interleaved PC-relative computations resolve to the declared symbols |

[Relocation tests](../Tests/M0.lean) move the startup block and linked
targets by 4 KiB and the stack independently. A separate fixture moves
both copy addresses, changes the BSS extent and moves the region parser.
The CPU-local test relocates the two address calculations and their
targets together, then rejects the original slot address. A synthetic
two-instruction call keeps the caller fixed and replaces both immediates
to move the callee from `pc + 0x1000` to `pc + 0x1ffe`. The proof uses
the same `Call.invoke` rule and checks signed displacement and JALR
alignment.
Negative tests cover a table/stack overlap, misalignment, a stale thunk
target and inconsistent PC-relative targets. These are alternate layouts
for proof instantiation. They do not load a second linked kernel.

### After relinking

1. Regenerate the two snapshots and the candidate schedules below. The
   symbol selector accepts exact names and stable fragments of Rust names.
   It requires a unique match and records the full resolved name, symbol
   index and address. Review the diff before accepting new bytes.
2. Rebuild. For an unchanged instruction sequence, a new placement often
   only changes the concrete symbol bindings and the proofs of address
   constraints. The [address-pair rule](../M0/Layout/AddressPair.lean) reads
   signed high and low displacements from decoded rows. The call rule
   likewise uses the linked displacement.
3. Recheck the actual artifact. The ELF check compares every used
   instruction window, including overlapping compressed fetches. It
   checks the generated symbols, layout and selected data bytes again.
   The offline build alone cannot detect replacement of a local ELF.
4. Run `lake env lean --run tools/m0_coverage.lean` before and after a
   change and retain each `.lake/m0/verified-pcs.tsv` separately. If
   the order of snapshot ranges is unchanged, join the reports by
   `snapshot`, `range_index` and `range_offset`. Compare the instruction
   widths and fetch windows to identify affected sites. For a compressed
   instruction the upper 16 bits belong to the next halfword.

The reset stub still enters at `0x80200000`. The mapped supervisor rules
use a fixed high 2 MiB leaf and a fixed DTB mapping. Individual parser
schedules, register choices, offsets inside functions, stack slots and
some packed data samples are specific to this build. Changes to those
inputs can require fresh certificates or proofs. The reusable contracts
do not quantify the complete reset path over every kernel layout.

## Reusing a function proof

For `memcpy`, the [specification](../M0/Memory/Copy/Spec.lean) states the
register arguments, ownership of both buffers, the return PC and the
copied contents. The [proof](../M0/Memory/Copy/Proof.lean) composes the entry,
loop and return rules. The [link module](../M0/Memory/Copy/Link.lean) provides
`Copy.linked` and the caller-facing `Copy.memcpy` theorem.
This contract covers disjoint, eight-byte-aligned buffers in the high
2 MiB leaf and lengths divisible by eight and at least 16 bytes.

## Checking or refreshing the inputs

Run these commands at the repository root with the [M0 artifacts](m0.md)
in place. The Python check needs the matching DTB and `llvm-objdump`.

```sh
lake build M0
lake env lean --run tools/m0_snapshot.lean --check
python -B tools/m0_rust_trace.py --regions --check
lake lean tools/verify_m0.lean
```

The first check regenerates both snapshots in memory and compares both
files, including bytes outside the executed paths. The second
reproduces the parser ranges, schedules and input projections. The
final command independently checks the used instruction windows against
the linked ELF and instantiates the artifact theorems. See the
[verification scope](m0.md) for the assumptions and remaining gap.

If relinking changes the layout, review the symbol names and spans in
[the snapshot tool](../tools/m0_snapshot.lean) first. The tool scans
`.symtab` and rejects missing or ambiguous defined names. Lean checks
the recorded index, name and address of each binding. Some internal
labels, data addresses and compiler-generated symbol fragments still depend on this
build. Adjust them and the candidate trace endpoints as needed.

To deliberately rewrite the generated inputs, build just the generator
dependencies first. This also works while client proofs are out of date.

```sh
lake build M0.Code.Elf MachCSL.Binary.Symbols MachCSL.Binary.Text
lake env lean --run tools/m0_snapshot.lean --emit
python -B tools/m0_rust_trace.py --regions --emit
```

Review the resulting diff, rebuild the proofs and rerun the checks above.
