# OSTD verification roadmap

The goal is to prove memory safety for linked OSTD kernels and turn
individual machine-code proofs into reusable contracts. A linked ELF
fixes Rust monomorphizations, relocations and link-time optimizations
that a standalone `.rlib` may leave to the downstream build.

## From M0 to M1

[M0](m0.md#proof-boundaries) follows one boot hart. On the ordinary path
it releases the boot page table borrow, initializes both allocation
pools and constructs the permanent root and its 256 child tables.

1. Continue the [direct-map proof](../Verification/M0/DirectMap.lean)
   at the [current endpoints](../M0/Runtime/Kspace/Table/Boot/KernelStart/Returned.lean).
   Extend the descriptor loop across changes of leaf size and guard.
   Prove cache refills for descriptor and kernel tables. Carry the
   status words and instruction windows into the [post-activation
   checks](../Verification/M0/Late.lean). Continue after the RCU claim at
   `rcuSlow[15]` through monitor construction and publication. Track the
   [occupied root slot](m0-audit.md) separately on the 512 GiB path.
2. Extend the logging and descriptor proofs to AP allocations across
   4 GiB. Account for descriptor stores beyond the bootstrap mapping.
3. Transfer ownership from the [temporary mappings](../MachCSL/WpBootPage.lean)
   to [shared kernel mappings](../MachCSL/WpPtWalk.lean) and follow the
   remaining initialization calls.

## M1–M7 — Extend the proof one operation at a time

OSTD's [`start_kernel`](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/boot/mod.rs#L201-L214)
calls [`init`](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/lib.rs#L81-L115)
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

Keep reusable machine and [ELF rules](../MachCSL/Binary/) in MachCSL.
Separate [function contracts, execution proofs and linking](binary.md#reusing-a-function-proof)
in [M0](../M0/). Instantiate them on the linked [client](../kernels/m0/)
in [Verification/M0](../Verification/M0/). For each milestone, record
the artifact, theorem, assumptions and a regression test. When generalizing
a contract, derive existing special cases from it and remove duplicate proofs.

A [whole-machine result](../README.md#scope-of-the-guarantees) must account
for firmware, interrupts, devices and other harts. Applying contracts to a
production image requires checking its code, layout and calling assumptions.
Extending the result to safe Rust clients also requires connecting Rust's
safety rules to the machine-level contracts.
