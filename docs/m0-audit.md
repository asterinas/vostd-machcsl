# M0 boot cases for OSTD review

These cases distinguish a model boundary, a reachable failure in the
linked program and a violation of an OSTD guarantee. Keep the input,
the strongest checked result and the remaining question together when
adding a case. Run `lake build Tests.M0.Geometry Tests.M0.Descriptors`
to check the sizing examples without building a new kernel.

The earlier cases used an executable built from Asterinas
[`2a18de486f6d`](https://github.com/asterinas/asterinas/tree/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd)
with OSDK 0.19.0. Its SHA-256 is
`fd80a3f350dc09805f8e41567dd7e3fa94eb36657b4ea729190acebcd6d2570a`.
The [migration report](m0-migration-6764cd887.md) identifies the later ELF
used for cases 6 through 9.
The rounded image end remains unchanged. On that build the two PCs in
cases 3 and 4 are `KA.skipNode + 0x26a` (`0xffffffff80273b58`) and
`KA.initramfs + 0xca` (`0xffffffff80263816`), respectively.

## 1. Descriptor initialization exhausts the pool before mapping

**Open.** The allocator arithmetic is checked. Whether OSTD promises to
boot on a machine with this little usable memory remains to be established.

[`shiftedBudget`](../Tests/M0/Geometry.lean) uses 514 harts, 4 KiB pages,
RAM `[0x80001000, 0x806ae000)`, a firmware reservation of `0x1ff000` bytes
and a 2 MiB DTB reservation starting at `0x804ae000`. The linked image
ends at `0x80290000` after rounding. The 1,709 RAM pages break down as follows.

| Use | Pages |
| --- | ---: |
| Firmware and linked image | 655 |
| AP pointer array for 513 entries | 2 |
| Per-AP copies | 513 |
| Frame descriptors starting at `0x80493000` | 27 |
| DTB reservation | 512 |
| Left in the selected early pools | 0 |

The descriptor store loop fits. The next 4 KiB request returns `none`.
The Sv48 mapping starts in an empty root slot and needs three child
tables for this range. Raising the RAM size to 1,710, 1,711 or 1,712 pages
leaves one, two or three directly accessible pages respectively. This
threshold covers the mapping budget only. In the same file,
`shiftedMapping` checks the destination selected by `Mapping.dest` for
all four inputs. The first three select the allocation failure entry
`Commit.panicPC`. The fourth reaches the end of mapping, `Leaf.done`.
These checks do not execute the panic handler or prove a successful boot.

The fixture reuses the reference DTB **length** of 4,342 bytes. It does
not establish the existence of a matching 514-hart DTB or a reset trace.
The reference board has eight harts. The `exhausted` example in the
same test file also exhibits an empty pool with a single hart and a
bank inside the reference machine.

In the pinned source, [frame initialization](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/mm/frame/meta.rs#L473-L497)
allocates the descriptors before calling `map_base_page`.
[An absent entry](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/mm/page_table/boot_pt.rs#L174-L186)
requires [a child table](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/mm/page_table/boot_pt.rs#L278-L296).
During this phase `alloc_child` unwraps the result of `early_alloc`.

**To resolve.** Check CPU limits and minimum-memory requirements, then
construct a supported DTB and machine configuration that reach this call.
Determine whether the intended policy permits an out-of-memory panic.
Reaching `unwrap_failed` alone establishes neither memory corruption nor
the behavior of the panic handler.

## 2. Physical storage beyond the bootstrap direct map

**Open.** The [`outside` fixture](../Tests/M0/Descriptors.lean) selects
physical address `2^39` for the descriptor array. The bootstrap linear
window ends there. The replay access check fails at the first descriptor
store, with zero completed descriptors. A replay stop does not establish
how the hardware handles that access.

**To resolve.** Check the physical-memory limits and boot mappings of
supported RISC-V platforms. Establish the actual exception or translation
behavior for a reachable layout before classifying this as a kernel issue.

## 3. Padding between CPU siblings

**Parser diagnostic.** The [two-hart fixture](../Verification/M0/Regression/RejectedSibling.lean)
inserts one `FDT_NOP` just before the second CPU. The resource decoder
still finds both IDs. From the common parser entry the linked code runs
3,663 blocks to `skip_node + 0x26a` (`0xffffffff80273c08`). After the
padding it sees `FDT_BEGIN_NODE` (1) where it expects `FDT_END_NODE` (2).
The proof establishes this branch and rules out a successful `BootFile`
for the current block table. It stops before the diagnostic handler.
Other padding positions can take different branches. This case provides
no evidence of a memory-safety violation.

## 4. Incomplete initramfs bounds

**Input contract.** The [range reader](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/arch/riscv/boot/mod.rs#L131-L135)
returns `None` if either bound is absent or fails integer decoding.
The [four-CPU fixture](../Verification/M0/Regression/Ignored.lean)
has an eight-byte `linux,initrd-start` and a three-byte
`linux,initrd-end`. Both range queries must take the `None` branch.
Two valid equal bounds instead take the `Some` branch at
`0xffffffff8025fb98`. Even a zero-length module changes the sequence of
records sent to [region normalization](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/arch/riscv/boot/mod.rs#L108-L128).
The current proof excludes that extra record. This is a verification
boundary and does not establish a kernel failure.

## 5. Lifetime of the RAM prefix below the image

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
`MetaSlot::get_from_unused`. The descriptor and the payload are in
different memory regions. A proof of descriptor ownership alone cannot
justify zeroing the payload. The firmware layout and the absence of a
separate reservation in this DTB matter to this example.

## 6. Balancing requests less than one page

**OSDK frame allocator, linked revision 6764cd887.** The
[hardware regression](../Verification/M0/Regression/Hardware.lean)
uses the four-slot QEMU template, enables hart IDs 15, 13 and 9, and
enters on hart 9. The board provides 8 GiB. The DTB advertises only
161 pages in `[0x801ff000, 0x802a0000)`. Its 5,734 bytes start at
`0x8029d000`. The firmware prefix is one page. The file is decoded
and the supervisor theorem applies to this placement. Run
`lake build +Verification.M0.Regression.Hardware` with the QEMU fixtures.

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

## 7. Contiguous allocation at the first permanent page table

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

## 8. Occupied root entry on the first 512 GiB mapping

**Panic call in the linked program.** On the same 16-hart board with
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
descriptor placement bound in case 2.

Run `lake build +Verification.M0.Regression.DirectMap` with the M0
artifacts. Check whether the intended platform range permits this
configuration and whether the mapper should limit leaf size below
the shared root level.

## 9. Padding before a root device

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
