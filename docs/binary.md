# Proving machine code from an ELF

The [loader](../MachCSL/Binary/Elf.lean) reads a static little-endian
RISC-V ELF64 executable into a `File`. `File.loadWith` checks the program
headers, segment bounds, alignment, non-overlap and executable entry.
The resulting `Image` retains the original bytes and maps each `PT_LOAD`
segment into physical memory, zeroing its unbacked tail.

[`M0.File.loadFor`](../M0/Code/Elf.lean) supplies the address mapping and RAM
bank from the kernel's boot configuration. [`Image.fits`](../M0/Boot/Entry.lean)
also checks the firmware and device tree reservations.

## From bytes to instructions

The first 51 instructions of M0 run from `_start` up to the first
`SFENCE.VMA`. [M0/Boot/Prefix.lean](../M0/Boot/Prefix.lean) describes this range
without spelling out any instruction words.

```lean
def entryPC : Addr := KA._start
def fencePC : Addr := rv_pc% KA._start [51]

def prefixRows : List Row := rv_rows% KA.snapshot [entryPC, fencePC]
```

A snapshot is a list of virtual addresses, byte counts and packed
little-endian bytes. The offline build decodes rows from these checked-in
ranges. [The generator](../tools/m0_snapshot.lean) produces the
[boot](../M0/Code/Image.lean), [initialization](../M0/Code/InitImage.lean),
[AP fallback](../M0/Code/SpillImage.lean), [allocator](../M0/Code/AllocatorImage.lean),
[refill](../M0/Code/PoolImage.lean), [local pool search](../M0/Code/PoolMissImage.lean),
[metadata](../M0/Code/MetadataImage.lean) and [formatting](../M0/Code/FormatImage.lean)
snapshots from the same ELF. The [block bindings](../M0/Code/Blocks/Bindings.lean)
also come from that ELF. The [replay generator](../tools/m0_boot_trace.py)
packs additional fetches into [supplementary windows](../M0/Code/Blocks/Extra.lean).

The [artifact check](../Verification/M0/Image.lean) embeds the ELF.
[Reference](../Verification/M0/Reference.lean) reads the entry rows directly
from that image and proves equality with the offline prefix. Later
blocks check their used instruction windows against the image, including
[the page table walk](../Verification/M0/Format/Info.lean).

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
| `rv_pc% KA._start [51]` | Boundary after the first 51 instructions of the symbol | [Prefix](../M0/Boot/Prefix.lean) |
| `rv_next% countPC [2]` | Advance a named checkpoint by two instructions | [Page cache](../M0/Runtime/Kspace/Cache/Enter/Code.lean) |
| `rv_move% KA.snapshot (KA.memcpyImpl [0] => dst) [46, 47]` | Decode instruction 46 and relocate it relative to `dst` | [Copy loop](../M0/Memory/Copy/Rows.lean) |
| `elf_rows% image [lo, hi]` | Rows directly from a loaded image | [Entry check](../Verification/M0/Reference.lean) |
| `rv_row% KA.snapshot [pc]` | One row | [First high-half instruction](../M0/Boot/BootPage.lean) |
| `rv_rows% KA.snapshot [lo, hi]` | Consecutive rows | [Bare prefix](../M0/Boot/Prefix.lean) |
| `rv_code% KA.snapshot [lo, hi, lo2, hi2]` | PC and row pairs in the specified range order | [Copy loop and thunk](../M0/Memory/Copy/Rows.lean) |
| `rv_sites% KA.snapshot [lo, hi]` | M0 parser actions with proofs for the decoded rows | [Parser blocks](../M0/Runtime/Early/EarlySites.lean) |
| `rv_addr% KA.initSnapshot [hi, lo]` | Address materialized by a PC-relative pair | [Device tree keys](../M0/Layout/FdtKeys.lean) |
| `rv_addi% snapshot [pc]` | Decoded ADDI immediate, including compressed forms | [Frame allocator](../M0/Runtime/FrameAllocator/Immediate.lean) |

Each range includes its lower bound and excludes its upper bound. The
elaborator rejects a range ending partway through an instruction. Include
two extra bytes in the snapshot after a final compressed instruction
so the last four-byte lookup succeeds.

The [snapshot tool](../tools/m0_snapshot.lean) reads instruction widths
from executable segments. Its `window` arguments specify the **first and
last fetch**, inclusive. It saves four bytes at the last fetch and any
explicit trailing halfword requested by `padded`. The generated width
strings give both Python and Lean the same zero-based instruction indices.
For example, `"244"` gives boundaries at bytes 0, 2, 6 and 10.
[Lean](../M0/Code/Instruction.lean) expands each index to a PC during
elaboration. No width table or Python computation proves a decode,
a branch target or a memory access.

An RVC instruction can share half of its four-byte fetch with another
instruction, even across a function boundary. [FetchCover](../M0/Memory/FetchCover.lean)
uses the PCs in the two stages to propose which bytes to reuse and which
intervals to reserve. The kernel checks ownership in the earlier windows,
availability of the new intervals and coverage of all remaining bytes.
The [linked program](../M0/Code/ProgramLayout.lean) uses the same proposal
and checks its fetches against the earlier post-FDT windows.

Data addresses also come from the image. For example, the
[ISA probes](../M0/Certificates/Checks/ISA/Reads.lean) use the decoded
address of the extension table and [individual name pointers](../M0/Code/IsaNames.lean).
The [frame allocator](../M0/Runtime/FrameAllocator/Feed/Globals.lean)
reads both words of its trait object and checks the selected vtable
slot. These rules still depend on the compiled table and object formats.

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

Use [`Early.run_preserves`](../M0/Runtime/Early/EarlyPreserve.lean) for an
exact result and `Early.observe_path_live` when a partial observation
would discard a register needed later. [`PreservesRegs`](../M0/Boot/Live.lean)
composes these equalities across calls. For example, `Early.observe_boot`
preserves `gp = __cpu_local_start` so the [CPU ID stores](../M0/Runtime/Init/CpuLocal/Memory.lean)
can identify the physical slot. The [stack-frame rule](../M0/Runtime/Init/KernelInit/Live.lean)
and [processor search](../M0/Runtime/Init/Processors/Execute.lean) show how
to reuse one table certificate across an aligned copy.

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

The two BSS slots for the device tree and early information may occur
in either order. [The split proof](../M0/Memory/Init/InitMemZero.lean)
retains the gaps. The page-frame bounds, global pool and size counter,
CPU count, list ID and logger use their own symbols and checked intervals.
The [cache fields](../M0/Runtime/Kspace/Cache/Fields.lean) use displacements
from decoded loads. The [read-only range](../M0/Code/Rodata.lean) uses
the ELF section size and is checked by `Image.earlyLayoutOK`.

[`KA.linked`](../M0/Code/Linked.lean) supplies the layout from the recorded
ELF symbols. For example, the aligned copy loop is selected by indices
inside the implementation of `memcpy`. The thunk can have its own
address.

```lean
def loadAt (l : KernelLayout) : Switch.Code :=
  rv_move% KA.snapshot (KA.memcpyImpl [0] => l.memcpyImpl) [46, 47]
```

The left side selects bytes to decode. The right side supplies the PC
used in the proof. The selected instruction keeps its distance from
instruction zero in this build.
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

[Relocation tests](../Tests/M0.lean) vary the startup block, stack, copy
addresses, BSS extent, CPU-local targets and call immediates. They also
reject overlaps, misalignment and stale targets. These tests instantiate
alternative layouts on the same instruction data.

The stub enters the kernel at `0x80200000`. The high 2 MiB leaf stays
fixed while the [DTB placement](m0.md#dtb-placement) can vary. The complete
reset path still depends on this layout, register choices, stack slots
and some packed data samples.

## Reusing a function proof

Split a reusable operation into three modules. For the aligned `memcpy`
path, the contract requires disjoint buffers in the high 2 MiB leaf,
eight-byte alignment and a length divisible by eight and at least 16 bytes.

| Module | Responsibility |
| --- | --- |
| [Spec](../M0/Memory/Copy/Spec.lean) | State arguments, buffer ownership, return PC and copied contents. |
| [Proof](../M0/Memory/Copy/Proof.lean) | Compose the entry, loop and return for any placement satisfying the contract. |
| [Link](../M0/Memory/Copy/Link.lean) | Bind symbols and instructions and expose `Copy.linked` and `Copy.memcpy` to callers. |

## Checking or refreshing the inputs

Run these commands at the repository root with the [M0 artifacts](m0.md)
in place. The Python check needs the matching DTB and `llvm-objdump`.

```sh
lake build M0
lake env lean --run tools/m0_snapshot.lean --check
python -B tools/m0_rust_trace.py --regions --check
python -B tools/test_m0_layout.py
lake lean tools/verify_m0.lean
```

The snapshot check compares all its generated files in full and reports
symbol and range counts. The Python check reproduces parser ranges,
schedules and input projections. The final command verifies the used
instruction windows against the local ELF and instantiates the
[artifact theorems](m0.md#proof-boundaries).

### After relinking

1. Review the symbol names and spans in [the snapshot tool](../tools/m0_snapshot.lean).
   Each exact name or Rust name fragment must match a unique defined
   symbol in `.symtab`. Lean checks the recorded index, name and address.
2. If only placement changed, update the bindings and layout constraints.
   The [address-pair rule](../M0/Layout/AddressPair.lean) and call rule
   read signed displacements from decoded rows. Changes inside functions
   can require fresh local snapshots, schedules and proof steps.
3. To locate changes in the [reference prefix](m0.md#verification-modules),
   run `lake build +M0.Memory.FrameMeta` and then
   `lake env lean --run tools/m0_coverage.lean` on each revision. Then
   save each `.lake/m0/verified-pcs.tsv` separately. When
   range order is stable, compare widths and fetch windows by `snapshot`,
   `range_index` and `range_offset`. A compressed fetch includes the next
   halfword. For a comparison by phase that accounts for this, see the
   [M0 migration report](archive/m0-migration-6764cd887.md#instructions-in-the-verified-prefix).

To deliberately rewrite the generated inputs, build just the generator
dependencies first. This also works while client proofs are out of date.

```sh
lake build M0.Code.Elf M0.Code.Instruction MachCSL.Binary.Symbols MachCSL.Binary.Text
lake env lean --run tools/m0_snapshot.lean --emit
python -B tools/m0_rust_trace.py --regions --emit
```

With the [multi-hart fixtures](m0.md#multi-hart-and-ram-checks) in place,
run `python -B tools/m0_boot_trace.py --write`, then repeat with `--check`.
Each block name combines its symbol and the instruction index of its
first row. Adding a block or moving a function across another function
preserves unrelated names. The dispatch tree still uses linked PC order.
Reference replay schedules use local indices into their own generated
tables. The [generator tests](../tools/test_m0_layout.py) cover reordering
and changes in block count. The [Lean regression](../Tests/M0/Instruction.lean)
selects the same ADDI after a compressed and an ordinary NOP.

Changing an instruction's width moves later PCs automatically. The
proof can still depend on its operands, length or exact fetch trace.
Inserting instructions before a selected index, changing control flow or
changing a data structure's ABI can require new indices and proof steps.

Review the resulting diff, rebuild the proofs and rerun the checks above.

### Relinking experiment

For the [6764cd887 migration](archive/m0-migration-6764cd887.md), the same object
files were linked with two separate changes to the linker script.
One placed `start_kernel` early in `.text`, moving it from
`0xffffffff802677fe` to `0xffffffff80246010`. The other placed
`EARLY_INFO` before `DEVICE_TREE` in `.bss`. Each variant passed the
loader, layout and symbol checks. Direct ELF decoding matched the
entry's first 51 instructions and the six new local-pool windows
(140 distinct PCs) in both variants. Regeneration preserved all 842 block names and all seven
`Blocks/Part*.lean` files byte for byte. The dispatch trees and linked
data are image-specific. The end-to-end boot proof uses the regular
OSDK image. The two variants were checked only at the boundaries above.
