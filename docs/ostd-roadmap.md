# OSTD verification roadmap

Start with a minimal RV64 kernel linked against OSTD. Prove memory safety
for its machine code in MachCSL, then turn the proofs of individual OSTD
operations into contracts that other kernels can reuse.

**Status** — [M0](m0.md) follows the single-hart path from a fixed reset
program into frame metadata initialization for the checked QEMU input.
The proof reaches the call to `core::fmt::write` while the serial lock is held.
M1 remains open. The final continuation, other harts and production
firmware are outside this proof.

## Why start with a linked kernel?

A small kernel selects concrete Rust types and exercises the real OSTD
startup path. Its linked ELF contains the instructions after monomorphization,
relocation and link-time optimization. A standalone `.rlib` can still leave
generic instantiations and addresses to the downstream build.

The first proofs apply to a particular ELF and its stated machine assumptions.
Applying them to a production Asterinas image requires checking the relevant
code, data layout and calling assumptions against that image. A claim about
all safe Rust clients also requires a connection between Rust's safety rules
and the machine-level contracts.

## M0 — Verify the bootstrap and early device-tree access

[The client](../kernels/m0/src/lib.rs) uses OSTD's default RV64 features.
Its entry is an infinite spin loop. [The build tool](../tools/build_m0.py)
uses the OSDK and OSTD sources from the same local checkout.

1. The build records the source revision, toolchain, linker script digest,
   symbols and ELF digest in `.lake/m0/build.json`.
2. [The Lean loader](../M0/Code/Elf.lean) validates the ELF64 program headers
   and maps each loadable segment into a physical `BootImage`.
3. [The handoff and trace](../M0/Boot/Entry.lean) model an S-mode entry with
   translation disabled. The [bootstrap trace](../M0/Boot/Bootstrap.lean)
   checks the page-table writes, Sv48 activation and the jump to
   `bsp_boot_virt`. The fallback Sv39 mappings are checked separately.
4. [The artifact proof](../Verification/M0/Artifact.lean) checks the entry bytes,
   instantiates the Iris decoder and execution rules and checks the Sail
   postconditions for instructions 1, 11, 17, 67 and 68.
5. [The Iris block](../M0/Boot/BootProof.lean) composes 51 instructions up to
   the first fence, 16 instructions through the high-address jump and the
   first high-half AUIPC. It derives the page and TLB resources at the
   jump from the handoff resources. [The checks](../M0/Code/Checks.lean) compare
   the resulting general-purpose registers and PCs with Sail.
6. [The reset proof](../M0/Boot/Firmware/Reset.lean) supplies the SBI handoff using a
   checked machine-mode stub. The kernel enables Sv48, clears BSS, enters
   Rust and handles 17 SBI calls before reading the header.
7. [The continuous parser proof](../M0/DeviceTree/Arguments/ArgsBoot.lean) connects the
   constructor, two atomic initialization loops and the device-tree searches
   for the boot arguments and optional initramfs.
8. [Normalization](../M0/Memory/Regions/Normalize.lean) checks the six memory
   regions. [Publication](../M0/Runtime/Init/Publication.lean) copies the table into
   `EarlyBootInfo`. The [early allocator](../M0/Memory/Allocator.lean) selects
   its largest usable interval.
9. The [CPU-local proof](../M0/Runtime/Init/CpuLocal/Memory.lean) carries the boot
   CPU's `gp` through the parser, ISA checks, logging and processor count.
   It proves that the kernel stores CPU ID zero and CPU count one.
10. [Frame metadata initialization](../M0/Memory/FrameMeta.lean) computes the
    tracked range and starts logging it. The [page ownership proof](../M0/Memory/FrameMeta/Pages.lean)
    accounts for the two MiB required for metadata in the current boot.

Reaching `kernel_main` belongs to M1. The [shared kernel rules](../MachCSL/WpPtWalk.lean)
support mixed page sizes under RX/RW permissions. The [bootstrap rule](../MachCSL/WpBootPage.lean)
covers temporary RWX mappings separately. The remaining proof obligations
include returning from formatting, releasing the serial lock, verifying
`early_alloc` and initializing the metadata slots. The final continuation
and the transition to shared kernel mappings also remain open.

### Boot assumptions to resolve

| Area | Current model | Work for the OSTD kernel |
| --- | --- | --- |
| Entry | [Reset](../MachCSL/ArchReset.lean) starts in M-mode at `0x80000000`. | OSTD's [RISC-V entry](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/arch/riscv/boot/bsp_boot.S#L34-L51) expects the hart ID in `a0` and a device-tree physical address in `a1`. The fixed stub establishes this interface. Connecting real firmware remains open. |
| RAM and harts | [Board](../MachCSL/MachineConfig.lean) sets the hart count and a contiguous bank. [Power-on](../MachCSL/Lang.lean) starts all configured harts. The reference board has eight harts and 128 MiB. | Check the image, firmware and DTB against the selected bank. Account for the other harts during single-hart proofs. |
| Address translation | The [mixed-size walker](../MachCSL/Superpage.lean) covers every ordinary leaf size in Sv39, Sv48 and Sv57. [KernelMap.static_id](../MachCSL/KMap.lean) requires static entries to be identity mappings. | Check the [OSTD paging configuration](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/arch/riscv/mm/mod.rs#L29-L48), inspect the linked virtual and physical addresses and supply mapping claims for high virtual addresses. Track the change from bootstrap mappings to shared mappings. |

## M1–M7 — Extend the proof one operation at a time

OSTD's [`start_kernel`](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/boot/mod.rs#L183-L196)
calls [`init`](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/lib.rs#L73-L110)
before entering the function marked `#[ostd::main]`. Even the empty loop
therefore exercises allocator and page-table setup. Reuse the M0 kernel for
M1, then introduce small clients that exercise each additional API.

| Milestone | Kernel behavior | Proof goal |
| --- | --- | --- |
| M1 · `boot` | Initialize OSTD and enter the idle loop. | Prove safe initialization from the specified handoff. Establish ownership of the stack, frame metadata, allocator and active kernel mappings at `kernel_main`. |
| M2 · `frame` | Allocate, access and drop one frame. | Prove fresh, disjoint ownership on success, bounded initialization and access, and exactly one return to the allocator. Show allocation failure preserves the invariant. |
| M3 · `frame_ref` | Clone a frame handle and drop the handles in different orders. | Relate the reference count to live handles. Preserve the frame until the last release and rule out double free. |
| M4 · `page_table` | Create a page table, map a frame and unmap it. | Preserve page-table structure, permissions and frame ownership across updates, including [hardware A/D writes](atomic-pte-update.md). Account for translation invalidation before reuse. |
| M5 · `vm_space` | Access user memory in two address spaces. | Prove isolation of private mappings and show that invalid user accesses cannot modify protected kernel memory. |
| M6 · `smp` | Run competing operations on multiple harts. | Prove the shared invariants survive allowed interleavings of locks, AMOs and [LR/SC](lr-sc.md). State progress assumptions separately. |
| M7 · `untrusted_client` | Replace the fixed client with an arbitrary caller satisfying explicit contracts. | Prove that calls preserve OSTD's invariants under the stated ABI, ownership and callback obligations. Identify what a Rust-level argument must still establish about callers. |

## Proof organization

Keep reusable machine semantics in [MachCSL/](../MachCSL/). Use `Elf/` for
generic parsing and image proofs, `Ostd/` for platform assumptions and API
contracts, and `kernels/` for the small Rust clients. These three directories
are proposed additions.

For each milestone, record the exact artifact, the theorem, its assumptions
and a regression test. Track assumptions about firmware, interrupts, devices
and other harts until they are discharged or explicitly included in the final
statement. A whole-machine result requires the boot, resource, crash and trace
obligations of [`riscvPowerAdequacy`](../MachCSL/Adequacy.lean). Its scope is
the current MachCSL memory model. Refinement to RVWMO remains separate work.
