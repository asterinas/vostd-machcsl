# Proving machine code from an ELF

The [MachCSL binary modules](../MachCSL/Binary/) and
[tactics](../MachCSL/Tactic/) belong to the existing `MachCSL` library.
A client supplies the address layout, the code to follow, the resources
for instruction fetch and data access, and the desired postcondition.
M0 supplies those choices for one linked OSTD kernel.

## From bytes to instructions

The first 51 instructions of M0 run from `_start` up to the first
`SFENCE.VMA`. [M0/Prefix.lean](../M0/Prefix.lean) describes this range
without spelling out any instruction words.

```lean
def entryPC : Addr := KA._start
def fencePC : Addr := KA._start + 0xb2

def prefixRows : List Row := rv_rows% KA.snapshot [entryPC, fencePC]
```

The ordinary Lake build uses [M0/Image.lean](../M0/Image.lean), so it
works without an Asterinas checkout or local ELF. The snapshot contains
7 symbol bindings and 5,350 bytes in 26 ranges. Each range stores its
starting virtual address, byte count and little-endian bytes.

For the actual artifact, [tools/verify_m0.lean](../tools/verify_m0.lean)
reads the entire ELF at elaboration time. It also builds the prefix directly
from the loaded image and proves the two lists equal.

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
| `elf_rows% image [lo, hi]` | Rows directly from a loaded image | [Entry check](../tools/verify_m0.lean) |
| `rv_row% KA.snapshot [pc]` | One row | [First high-half instruction](../M0/BootPage.lean) |
| `rv_rows% KA.snapshot [lo, hi]` | Consecutive rows | [Bare prefix](../M0/Prefix.lean) |
| `rv_code% KA.snapshot [lo, hi, lo2, hi2]` | PC and row pairs in the specified range order | [Copy loop and thunk](../M0/Copy/Rows.lean) |
| `rv_sites% KA.snapshot [lo, hi]` | M0 parser actions with proofs for the decoded rows | [Parser blocks](../M0/EarlySites.lean) |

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

The [M0 executor](../M0/Executor.lean) handles register operations,
control flow and supported accesses to owned doubleword slots.
[Five initialization blocks](../M0/PostFdtSegments.lean) use it.
The caller still supplies a path. Loops need invariants or a checked
schedule. The [parser checker](../M0/EarlyCheck.lean) handles the
longer device-tree schedules and byte-level accesses separately.

## Reusing a function proof

For `memcpy`, the [specification](../M0/Copy/Spec.lean) states the
register arguments, ownership of both buffers, the return PC and the
copied contents. The [proof](../M0/Copy/Proof.lean) composes the entry,
loop and return rules. The [link module](../M0/Copy/Link.lean) provides
`Copy.linked` and the caller-facing `Copy.memcpy` theorem.
This contract covers disjoint, eight-byte-aligned buffers in the high
2 MiB leaf and lengths divisible by eight and at least 16 bytes.

## Checking or refreshing the inputs

Run these commands at the repository root with the [M0 artifacts](m0.md)
in place. The Python check needs the matching DTB and `llvm-objdump`.

```sh
lake build M0
lake env lean --run tools/m0_snapshot.lean --check
python -B tools/m0_rust_trace.py --args --check
lake env lean tools/verify_m0.lean
```

The first check regenerates the snapshot in memory and compares the
whole file, including bytes outside the executed paths. The second
reproduces the parser ranges, schedules and input projections. The
final command independently checks the used instruction windows against
the linked ELF and instantiates the artifact theorems. See the
[verification scope](m0.md) for the assumptions and remaining gap.

If relinking changes the layout, review the symbol names and spans in
[the snapshot tool](../tools/m0_snapshot.lean) first. The tool scans
`.symtab` and rejects missing or ambiguous defined names. Lean checks
the recorded index, name and address of each binding. Some internal
labels, data addresses and the mangled Rust symbol still depend on this
build. Adjust them and the candidate trace endpoints as needed.

To deliberately rewrite the generated inputs, build just the generator
dependencies first. This also works while client proofs are out of date.

```sh
lake build M0.Elf MachCSL.Binary.Symbols MachCSL.Binary.Text
lake env lean --run tools/m0_snapshot.lean --emit
python -B tools/m0_rust_trace.py --args --emit
```

Review the resulting diff, rebuild the proofs and rerun the checks above.
