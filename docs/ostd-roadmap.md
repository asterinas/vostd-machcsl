# OSTD verification roadmap

Start with a minimal RV64 kernel linked against OSTD. Prove memory safety
for its machine code in MachCSL, then turn the proofs of individual OSTD
operations into contracts that other kernels can reuse.

**Status** — M0 is the next milestone. The repository already contains the
Sail model, MachCSL and [instruction-level examples](../Tests/ArchSem.lean).
ELF import and the OSTD proofs below are planned work.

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

## M0 — Load a minimal kernel and verify its first instruction

Build a kernel with [OSDK](https://asterinas.github.io/book/osdk/guide/create-project.html)
for RV64 with one active boot hart. Use OSTD's default Sv48 configuration
and record the active `satp` mode separately at each stage of boot.
Keep the kernel body small enough to separate startup from the behavior of
individual OSTD APIs.

```rust
#![no_std]

#[ostd::main]
fn kernel_main() -> ! {
    loop {
        core::hint::spin_loop();
    }
}
```

1. **Capture the build.** Record the OSTD revision, Rust toolchain, target,
   features, linker settings and ELF digest. Keep symbols for locating
   `_start`, OSTD initialization and the kernel entry point.
2. **Construct the memory image.** Parse the ELF64 program headers in Lean.
   Check segment bounds and the load-address convention. Map each `PT_LOAD`
   segment into [BootImage](../MachCSL/BootImage.lean), including zero-filled
   bytes between the file size and the memory size. Resolve the entry PC to
   its loaded bytes using the boot mapping.
3. **Specify the handoff.** State the initial privilege mode, registers,
   memory layout, device tree and hart state. Record any firmware behavior
   assumed at the entry point.
4. **Prove the first step.** Adapt the fetch and execution proofs in
   [Tests/ArchSem.lean](../Tests/ArchSem.lean) to the actual instruction at
   `_start`. Derive its bytes from the ELF and prove its effect on the
   machine state under the handoff assumptions.

M0 is complete when a Lean test checks the link from the ELF bytes through
the first instruction's postcondition. Reaching `kernel_main` belongs to M1.

### Boot assumptions to resolve

| Area | Current model | Work for the OSTD kernel |
| --- | --- | --- |
| Entry | [Reset](../MachCSL/ArchReset.lean) starts in M-mode at `0x80000000`. | OSTD's [RISC-V entry](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/arch/riscv/boot/bsp_boot.S#L34-L51) expects the hart ID in `a0` and a device-tree physical address in `a1`. Start with an explicit SBI handoff assumption and track the proof from reset separately. |
| RAM and harts | [TsoMem](../MachCSL/TsoMem.lean) defines 128 MiB at `[0x80000000, 0x88000000)` and eight harts. [Power-on](../MachCSL/Lang.lean) starts all eight. | Check that the image, firmware and device tree fit without overlap. State how the other harts stay parked during single-hart proofs. |
| Address translation | The [paging proofs](../MachCSL/Paging.lean) cover Sv39, Sv48 and Sv57 with 4 KiB leaves. [KernelMap.static_id](../MachCSL/KMap.lean) requires static entries to be identity mappings. | Check the [OSTD paging configuration](https://github.com/asterinas/asterinas/blob/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd/src/arch/riscv/mm/mod.rs#L29-L48), inspect the linked virtual and physical addresses and supply mapping claims for high virtual addresses. Check for superpages before applying the leaf rules. |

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
