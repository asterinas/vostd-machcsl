# M0 boot cases for OSTD review

These eight cases apply to the [linked build](m0-migration-6764cd887.md)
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
lake build +Verification.M0.Regression.RejectedSibling +Verification.M0.Regression.RelocatedResult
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

| Advertised physical range | Capacity | First mapping attempt | Checked endpoint |
| --- | ---: | --- | --- |
| `[0x80000000, 2^39 - 4096)` | 510 GiB less 4 KiB | 1 GiB, child slot 0 vacant | `replace_cur_entry` at `0xffffffff802576fa` |
| `[0x80000000, 2^39)` | 510 GiB | 512 GiB, root slot 256 valid | `panic_fmt` at `0xffffffff80277256` |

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

## Padding between CPU siblings

**Parser diagnostic.** The [two-hart fixture](../Verification/M0/Regression/RejectedSibling.lean)
inserts one `FDT_NOP` just before the second CPU. The resource decoder
still finds both IDs. From the common parser entry the linked code runs
3,663 blocks to `skip_node + 0x26a` (`0xffffffff80273b58`). After the
padding it sees `FDT_BEGIN_NODE` (1) where it expects `FDT_END_NODE` (2).
The proof establishes this branch and rules out a successful `BootFile`
for the current block table. It stops before the diagnostic handler.
Other padding positions can take different branches. This case provides
no evidence of a memory-safety violation.

## Padding before a root device

**Parser diagnostic.** Two extended DTBs have identical lengths, string
offsets, RAM and hart IDs. Both grow the original structure by 180 bytes.
The [first tree](../Verification/M0/Regression/RelocatedSuffix.lean)
places a four-byte `FDT_NOP` between `/cpus` and `/soc`. The
[control](../Verification/M0/Regression/RelocatedLaunch.lean) moves
that word after the last root child, before the root end token.

The [failed queries](../Verification/M0/Regression/RejectedRootNop.lean)
start independently. From the common argument reader, the first tree
reaches `KA.chosen[47]` with `a0 = 0` in 2,353 blocks. From the initrd
reader it reaches `KA.initramfs[92]` with `a0 = 0` in 4,720 blocks.
The first trace rules out `BootFile` for that tree under the current
block table. Seven further instructions call `core::option::expect_failed`
with the 19 bytes `/chosen is required` from the ELF. The separate
initrd trace takes four more instructions to `core::option::unwrap_failed`.
The normal boot path does not proceed from the first failure to the
second query. Neither proof executes the handler body.

The [comparison](../Verification/M0/Regression/RelocatedResult.lean)
checks that the planner makes the same proposals for both trees for all
hart and reservation choices. Only the control passes the boot queries.
Determine which padding placements the OSTD reader should accept before
classifying this behavior. The traces establish no memory-safety violation.
