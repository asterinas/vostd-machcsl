# M0 boot cases for OSTD review

These eight cases apply to the [linked build](archive/m0-migration-6764cd887.md)
of Asterinas [`6764cd887`](https://github.com/asterinas/asterinas/tree/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd)
with OSDK 0.19.0. The SHA-256 of `.lake/m0/m0.elf` is
`e9881bdc0a567b7708310b0240b35af3783401c3f94a4cf78203437ae5a76c0c`.

The first six cases use the supervisor handoff contract for the boot hart.
The two parser cases start at individual queries. The proofs stop at the
indicated instruction or callee entry. None establishes memory corruption.
The [proof guide](m0.md#proof-boundaries) describes the assumptions.

Run these checks with the matching ELF and QEMU DTBs.

```sh
lake build +Tests.M0.Geometry +Tests.M0.Descriptors +Verification.M0.Regression.DescriptorLimits
lake build +Verification.M0.Regression.Hardware +Verification.M0.Regression.DirectMap
lake build +Verification.M0.Regression.SkipTail +Verification.M0.Regression.FindTail +Verification.M0.Regression.RelocatedResult
```

## Descriptor mapping exhausts the early allocator

**Allocation failure.** The [one-hart regression](../Verification/M0/Regression/DescriptorLimits.lean)
advertises 152 pages in `[0x801ff000, 0x80297000)`. Firmware takes one
page and the rounded image takes 144. The four descriptor pages fill
the gap before the three-page DTB reservation at `0x80294000`.
The first child-table allocation then fails. From supervisor entry,
`supervisor .exhausted` reaches `Option::unwrap_failed` at
`0xffffffff80277904`.

[Frame initialization](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/mm/frame/meta.rs#L476-L493)
allocates the descriptors before mapping them. An
[absent entry](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/mm/page_table/boot_pt.rs#L173-L185)
requires a [child table](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/mm/page_table/boot_pt.rs#L278-L290).
During this phase `alloc_child` unwraps the result of `early_alloc`.
Check the minimum supported memory and whether this failure is intentional.

The [514-hart sizing test](../Tests/M0/Geometry.lean) checks the same
budget separately. Of 1,709 pages, 655 hold firmware and the image,
two hold AP pointers, 513 hold AP copies, 27 hold descriptors and 512
are reserved for the DTB. The mapping requires three more pages.
`shiftedMapping` selects the failure entry for 1,709 through 1,711 pages
and completes mapping at 1,712. This calculation uses the reference DTB
length. It does not supply a 514-hart DTB.

## Descriptor storage beyond the bootstrap direct map

**Unmapped address.** The [second one-hart input](../Verification/M0/Regression/DescriptorLimits.lean)
advertises 2 TiB from `0x80000000` and places the DTB at `2^39 - 8192`.
The allocator selects `2^39` for the array. The bootstrap linear window
ends there. `supervisor .outside` reaches the first store at
`frameMeta + 0x188` with zero descriptors initialized.

[`blockedRoot`](../Verification/M0/Output.lean) identifies the store
address `0xffff808000000000` and the zero PTE in root slot 257.
[`descriptorBlocked`](../M0/Runtime/Metadata/DescriptorPath.lean) shows
that the next replay step fails its access check. The result leaves TLB
contents and trap delivery open. Check whether supported platforms can
place descriptor storage beyond this window.

## Lifetime of the RAM prefix below the image

**Open platform assumption.** The [launch layout](../M0/Layout/BootConfig.lean)
sets `kernelFloor` to the RAM base plus `firmwareBytes`. The
[ELF placement check](../M0/Boot/Entry.lean) uses this floor to keep
the loaded image above the prefix. On the current single-bank path
without a separate reservation record, [`Advance.firstValue`](../M0/Runtime/FrameAllocator/Advance/Link.lean)
identifies the first submitted interval as
[`Submit.initial`](../M0/Runtime/FrameAllocator/Submit/Spec.lean),
from the RAM base to the physical image start. For the reference
configuration this is `[0x80000000, 0x80200000)`.

The allocator's coverage theorem is relative to the regions OSTD
received. Placing the ELF above firmware does not establish that those
pages stay reserved after handoff. Check which pages the reset stub
can relinquish and how a platform with resident firmware communicates
its reservations before applying the result there. Registering a block
in the free lists alone does not show that its payload was overwritten.

**First allocation from the prefix.** The
[`fromPrefix` regression](../Verification/M0/Regression/Hardware.lean)
uses three enabled harts and 170 advertised pages starting at
`0x801f8000`. The eight-page firmware prefix ends exactly at the ELF
load address. The first 32 KiB cache refill selects that entire prefix
at order 3. The constructor passes its first page to
`MetaSlot::get_from_unused`. The supervisor path reaches `memset` at
`0xffffffff8027841e` before clearing this page. The proof stops there
because the payload is below the permitted write range. The reservation
in the launch configuration alone cannot protect resident firmware.
[The RISC-V region collector](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/arch/riscv/boot/mod.rs#L64-L103)
also reads DTB reservations, which this fixture lacks.

## Balancing requests less than one page

**OSDK frame allocator.** The
[hardware regression](../Verification/M0/Regression/Hardware.lean)
uses the four-slot QEMU template, enables hart IDs 15, 13 and 9, and
enters on hart 9. The board provides 8 GiB. The DTB advertises only
161 pages in `[0x801ff000, 0x802a0000)`. Its 5,734 bytes start at
`0x8029d000`. The firmware prefix is one page. The file is decoded
and the supervisor theorem applies to this placement.

The first request for eight pages fails. Five free pages remain.
[The balancing policy](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/osdk/deps/frame-allocator/src/pools/balancing.rs)
divides 20,480 bytes by three enabled CPUs, then by two, and asks to
transfer 3,413 bytes. In
[`lesser_order_of`](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/osdk/deps/frame-allocator/src/chunk.rs#L26-L32)
integer division by 4,096 yields zero pages. Subtracting one from
the resulting zero bit length gives `0xffffffff` in this ELF.
[The order theorem](../M0/Runtime/Kspace/Pool/Balance/Amount.lean)
also covers the interval from 16 through 8,191 bytes per CPU when the
local pool is empty. An independent [512-CPU sizing example](../Tests/M0/Descriptors.lean)
shows that the same branch can follow a successful eight-page debit.
That example uses a length fixture only.

The global search rejects orders above 31. The first recursive call
reduces the order by one and moves the stack pointer down 64 bytes.
[The linked prefix](../M0/Runtime/Kspace/Refill/Depth.lean) follows
239 such calls, or 14,340 dynamic instructions. At the next entry
192 bytes remain above the lower edge of the stack span in this proof.
This edge is inside the bootstrap stack. The proof does not establish
a physical stack overflow, a trap or memory corruption.

**To resolve.** Check minimum supported memory and whether balancing
should skip transfers smaller than one page. Extend the stack proof
before drawing conclusions about writes beyond its current span.

## Contiguous allocation at the first permanent page table

**Resource boundary.** In the same [four-slot regression](../Verification/M0/Regression/Hardware.lean),
the `adjacent` theorem compares 171 and 172 advertised pages with the
same one-page firmware prefix. The DTB stays three pages below the
end of RAM. With 171 pages the lists hold 15 free pages, but no block
of order 3 or above. The one-page request triggers an eight-page cache
refill. The allocator returns failure after balancing and the caller
reaches the linked `Result::unwrap_failed` entry. With one more page
the lists hold 16 free pages and the first order-3 search succeeds.
The root and seven children consume the first batch. At slot 263 the
local search misses again and the global pool cannot supply another
order-3 block. Both executions reach the same Rust failure handler,
at different requests. The proof stops at the call into Rust's panic
machinery. The minimum memory required by OSTD and the intended
fallback policy for a small or fragmented bank need separate review.

## Occupied root entry on the first 512 GiB mapping

**Panic call in the linked program.** On a 16-hart board with
512 GiB of RAM, select hart 13 as the only enabled CPU. Reserve a 2 MiB
firmware prefix and place the DTB at physical address `0x100000000`.
The [paired regression](../Verification/M0/Regression/DirectMap.lean)
changes the length of the advertised bank by one page. Both inputs
complete all 33 batches of permanent page-table construction.

| Advertised physical range | Capacity | First mapping attempt | First branch destination |
| --- | ---: | --- | --- |
| `[0x80000000, 2^39 - 4096)` | 510 GiB less 4 KiB | 1 GiB, child slot 0 vacant | `replace_cur_entry` at `0xffffffff802576fa` |
| `[0x80000000, 2^39)` | 510 GiB | 512 GiB, root slot 256 valid | `panic_fmt` at `0xffffffff80277256` |

On the first row, the [direct-map proof](../Verification/M0/Regression/DirectMap.lean)
installs 511 leaves at each of the 1 GiB, 2 MiB and 4 KiB levels and leaves
the last 4 KiB slot empty. It then releases the guards, reads root slot
448 for the descriptors and reaches the level-three child lock entry.

[Kernel space](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/mm/kspace/mod.rs#L245-L261)
maps from physical address zero up to the exclusive physical end.
Consequently a bank starting at 2 GiB can trigger a 512 GiB request
with just 510 GiB of advertised capacity. The [RISC-V configuration](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/arch/riscv/mm/mod.rs#L29-L36)
allows level four. The [shared kernel root](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/mm/page_table/mod.rs#L343-L357)
already has child tables in slots 256 through 511. The first level-four
request therefore encounters a valid nonleaf entry where
[`CursorMut::map`](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/mm/page_table/cursor/mod.rs#L475-L479)
requires an absent entry.

[`firstMap` and `mapDiagnostic`](../Verification/M0/Output.lean)
connect the load at `0xffffffff802578d6` and the test at
`0xffffffff802578da` to the call arguments and the ELF string
`mapping over an already mapped page`. The supervisor proof stops at
the callee entry. It does not establish termination, the effects of
the panic handler or memory corruption. This collision concerns the
page size selected for the permanent map, independently of the
[descriptor placement bound](#descriptor-storage-beyond-the-bootstrap-direct-map).

Check whether the intended platform range permits this
configuration and whether the mapper should limit leaf size below
the shared root level.

## FDT padding and library behavior

The [DTB acceptance profiles](m0-dtb.md) separate the format constraints,
the behavior of the pinned parser and the inputs covered by the
machine-code proofs. The cases below concern the pinned parser.

Both failures below originate in the traversal code of
[`fdt` 0.1.5](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/Cargo.lock#L813-L818).
[DTSpec §5.4.1](https://devicetree-specification.readthedocs.io/en/stable/flattened-format.html#lexical-structure)
requires parsers to ignore `FDT_NOP`. A subsequent child may start
immediately after the padding. Both readers finish their child loop
when they see the NOP, skip padding and then expect the parent to end.
Neither resumes iteration when the next token starts another child.

We also ran the crate alone on x86-64 Linux with the build's Rust nightly
and the archive checksum from the lockfile. All four buffers passed
`Fdt::new`. Each lookup below started independently on the same buffer.

| DTB bytes | `find_node("/chosen")` | `chosen().bootargs().unwrap_or("")` |
| --- | --- | --- |
| Original `virt-2-64.dtb` (4,806) | Found | Returned |
| `RejectedSiblingChecks.tree` (4,810) | Assertion in `skip_current_node` | Same assertion |
| `RelocatedSuffix.long` (1,352) | `None` | Failed in `Fdt::chosen` |
| `RelocatedLaunch.tree` (1,352) | Found | Returned |

The host comparison isolates the dependency. The Lean traces below
check the actual RISC-V paths. These are compatibility failures.
Neither test establishes memory corruption or validates all DTB bindings.

<details>
<summary>Reproduce the library comparison</summary>

Build the fixtures in [the M0 checks](m0.md#multi-hart-and-ram-checks).
Run the following as a Lean file in the project with `lake lean`.

```lean
import Verification.M0.Regression.RejectedSibling
import Verification.M0.Regression.RejectedRootNop
import Verification.M0.Regression.RelocatedLaunch
open M0 M0.Regression
#eval IO.FS.writeBinFile ".lake/m0/sibling.dtb" (rawBytes RejectedSiblingChecks.tree)
#eval IO.FS.writeBinFile ".lake/m0/root.dtb" (rawBytes RelocatedSuffix.long)
#eval IO.FS.writeBinFile ".lake/m0/control.dtb" (rawBytes RelocatedLaunch.tree)
```

In a host Rust program using `fdt = "=0.1.5"` and unwinding panics,
pass each of the four paths as a separate argument. An `Err` from
`catch_unwind` records the panic. The default hook prints its location.

```rust
fn main() {
    for path in std::env::args().skip(1) {
        let bytes = std::fs::read(&path).unwrap();
        let tree = fdt::Fdt::new(&bytes).unwrap();
        let lookup = std::panic::catch_unwind(|| tree.find_node("/chosen").is_some());
        let args = std::panic::catch_unwind(|| tree.chosen().bootargs().unwrap_or(""));
        println!("{path} {lookup:?} {args:?}");
    }
}
```

</details>

### Padding between CPU siblings

**Library assertion.** The [two-hart fixture](../Verification/M0/Regression/RejectedSibling.lean)
inserts one `FDT_NOP` just before the second CPU. The resource decoder
still finds both IDs. From the common parser entry the linked code runs
3,663 blocks to `skip_current_node + 0x26a` (`0xffffffff80273b58`).
When searching for `/chosen`, [the library skips the nonmatching CPU subtree](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/node.rs#L356-L363).
After the NOP at file offset `0x400`, [the assertion](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/node.rs#L466-L472)
receives `FDT_BEGIN_NODE` (1) for `cpu@1` where it expects `FDT_END_NODE` (2).
OSTD has yet to receive a lookup result.
The proof establishes this branch and rules out a successful `BootFile`
for the current block table. It stops before the diagnostic handler.

The [child-return proof](../Verification/M0/Regression/SkipTail.lean)
reuses the first 3,657 blocks and derives the last six from the DTB.
The same rule admits any positive number of NOPs. A local control
with two NOPs before an end token reaches register restoration in eight
blocks from the supplied frame.

### Padding before a root device

**Library lookup failure and caller behavior.** Two extended DTBs have identical lengths, string
offsets, RAM and hart IDs. Both grow the original structure by 180 bytes.
The [first tree](../Verification/M0/Regression/RelocatedSuffix.lean)
places a four-byte `FDT_NOP` between `/cpus` and `/soc`. The
[control](../Verification/M0/Regression/RelocatedLaunch.lean) moves
that word after the last root child, before the root end token.

In the first tree, [`find_node`](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/node.rs#L380-L392)
stops at offset `0x400`, skips the NOP and consumes the start of
`/soc`. It returns `None` before reaching `/chosen` at `0x4b4`.
[`Fdt::chosen`](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/lib.rs#L221-L224)
calls `expect` inside the crate. The [OSTD command-line fallback](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/arch/riscv/boot/mod.rs#L33-L35)
applies only to the `bootargs` property, after that call succeeds.
The [separate initramfs lookup](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/arch/riscv/boot/mod.rs#L131-L135)
uses the library's optional result directly. Here OSTD itself calls
`unwrap` on the missing node.

The [failed queries](../Verification/M0/Regression/RejectedRootNop.lean)
start independently. From the common argument reader, the first tree
reaches `KA.chosen[47]` with `a0 = 0` in 2,353 blocks. From the initrd
reader it reaches `KA.initramfs[92]` with `a0 = 0` in 4,720 blocks.
The first trace rules out `BootFile` for that tree under the current
block table. Seven further instructions call `core::option::expect_failed`
with the 19 bytes `/chosen is required` from the ELF. The separate
initrd trace takes four more instructions to `core::option::unwrap_failed`.
[Boot order](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/arch/riscv/boot/mod.rs#L165-L171)
puts the command-line query first, so a single boot never encounters
both failures. Neither proof executes the handler body.

The [root lookup proof](../Verification/M0/Regression/FindTail.lean)
reuses 2,342 blocks to the next-child test. Nine blocks later the
result slot is zero, while `a0` still holds the remaining length of
196 bytes. Two more blocks return zero in `a0` to the caller.

The [comparison](../Verification/M0/Regression/RelocatedResult.lean)
checks that the planner makes the same proposals for both trees for all
hart and reservation choices. Only the control passes the boot queries.
Review both child loops in the dependency and retest these pairs after
any update. Separately decide whether OSTD requires a `/chosen` node
when firmware genuinely omits it. In both fixtures the node is present.
