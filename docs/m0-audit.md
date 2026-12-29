# M0 boot cases for OSTD review

These cases distinguish a model boundary, a reachable failure in the
linked program and a violation of an OSTD guarantee. Keep the input,
the strongest checked result and the remaining question together when
adding a case. Run `lake build Tests.M0.Geometry Tests.M0.Descriptors`
to check the sizing examples without building a new kernel.

The executable used here was built from Asterinas
[`2a18de486f6d`](https://github.com/asterinas/asterinas/tree/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd)
with OSDK 0.19.0. Its SHA-256 is
`fd80a3f350dc09805f8e41567dd7e3fa94eb36657b4ea729190acebcd6d2570a`.
The [migration report](m0-migration-6764cd887.md) identifies the later ELF.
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
