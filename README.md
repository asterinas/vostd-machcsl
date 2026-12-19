# vostd-machcsl

This repository provides Lean infrastructure for verifying the memory safety of [Asterinas OSTD](https://github.com/asterinas/asterinas/tree/main/ostd) at the machine-code level. It uses Iris to reason about registers, memory, and page tables under the Sail RISC-V semantics.

## Build and test

Install elan and Git, then run these commands from the repository root. The first build downloads Iris, Batteries, and Qq. The repository includes the generated RISC-V model, so you can build it without a Sail compiler, a cross-compiler, or a kernel ELF file.

```sh
lake build
lake test
lake build LeanRV64D SailTest
```

- `lake build` checks the framework exported by [MachCSL.lean](MachCSL.lean), including the model components and proofs it depends on.
- `lake test` checks [Tests/Smoke.lean](Tests/Smoke.lean). The test loads the four bytes of `addi a0, zero, 1` into RAM and proves that the initial instruction fetch returns `0x00100513`. It checks zero-filling and the upper bound of RAM, then uses the Sail decoder to prove the decoding facts required by the instruction rules for machine mode and supervisor mode. It also prints the axioms on which the general adequacy theorem depends.
- `lake build LeanRV64D SailTest` checks all generated model modules and the tests bundled with lean-sail.

The `lean-toolchain` file tracks `leanprover/lean4:stable`. We verified the build with Lean 4.37.1 and [iris-lean v4.37.1](https://github.com/leanprover-community/iris-lean/tree/2875e0dfa76ed81e71d0df8cdd04973b96c711b1/Iris). [lake-manifest.json](lake-manifest.json) pins the dependency revisions. To reproduce the build and tests after `stable` changes, run `lake +leanprover/lean4:v4.37.1 build` and `lake +leanprover/lean4:v4.37.1 test`. If the first build uses too much memory, set `LEAN_NUM_THREADS` to limit parallelism.

## Using the framework

Add `import MachCSL` to a Lean file to use the framework. If you only need the instruction semantics, use `import LeanRV64D`.

| Modules | Purpose |
| --- | --- |
| [Lang](MachCSL/Lang.lean), [TsoMem](MachCSL/TsoMem.lean) | Interpret Sail events as interleaved execution on a multicore machine. Define per-byte histories, read views, reservations, and device access. |
| [Resources](MachCSL/Resources.lean), [Wp](MachCSL/Wp.lean) | Define Iris resources, the state interpretation, weakest preconditions for Sail computations, and rules for individual events. |
| [DecodeBridge](MachCSL/DecodeBridge.lean), [WpSmodeRules](MachCSL/WpSmodeRules.lean) | Connect decoding facts about concrete instruction words to instruction-level proofs. |
| [Pte](MachCSL/Pte.lean), [PtTree](MachCSL/PtTree.lean), [WpPtWalk](MachCSL/WpPtWalk.lean), [UWalk](MachCSL/UWalk.lean) | Model Sv39 page table entries, page table trees, and the accessed and dirty bits shared by hardware and software. Provide proofs about address translation. |
| [Power](MachCSL/Power.lean), [Adequacy](MachCSL/Adequacy.lean) | Prove that execution can proceed and that traces satisfy a given property, provided the client discharges the proof obligations at power-on. |

## Kernel integration and assumptions

1. **Boot image.** [BootImage](MachCSL/BootImage.lean) represents the loaded image as a function from physical addresses to bytes. Use `BootImage.ofBytes` for a single contiguous segment or define `BootImage.byte` directly for multiple segments. `Expr.power image` reuses the same image on every reboot. `bootFacts.history` and `bootFacts.read` describe the memory history and visible values at time zero.
2. **Kernel layout.** The client supplies the addresses of per-hart bookkeeping cells through [KernelGeom](MachCSL/KCtx.lean). `KernelImage` provides read-only resources. [KernelMap](MachCSL/KMap.lean) requires static mappings to be identity mappings. Before applying these rules, check the kernel's address layout and its stack, register, and interrupt conventions.
3. **Reference platform.** The upstream configuration uses 8 harts, 128 MiB of RAM at `[0x80000000, 0x88000000)`, a reset address of `0x80000000`, and the TSO memory model. The Sv39 and PMP rules each have their own preconditions. Review the semantics and proofs before targeting a different board configuration or switching to RVWMO.
4. **Platform hooks and proof obligations.** [PlatformHooks](model/PlatformHooks.lean) implements some Sail platform hooks and leaves two LR/SC predicates opaque. The generated [RiscvExtras](model/Lean_RV64D/LeanRV64D/RiscvExtras.lean) module still contains external declarations. When reasoning about a new instruction path, check which hooks and axioms it uses. To apply `MachCSL.riscvPowerAdequacy`, the client must discharge proof obligations for boot, resources, and traces, among others.

## Sources and licenses

- The framework comes from the [Lean branch of mit-pdos/xv6iris](https://github.com/mit-pdos/xv6iris/tree/5cb9df992c45829f6210b3e4176962d7b7a4c408). It excludes the kernel ELF data, fixed offsets into per-hart structures, xv6-specific spinlock and context-switch layouts, and the dependency on the `Xv6` proof library. Some original comments still refer to the upstream design.
- The [model](model/) directory contains the generated [Sail RISC-V model](https://github.com/zeldovich/sail-riscv/tree/070832a1e4b086f0c6f7635de54cc2b4cfd66993) checked into xv6iris. See the [model license](model/LICENCE), `model/sail-config-rv64d.json`, and `model/sail-modules.txt`. The port differs from the output of the [upstream generation script](https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/tools/regen_sail_model.sh) in three ways. It renames the handwritten hooks module to `PlatformHooks`, qualifies `LeanRV64D.assert`, and adjusts a device tree generator parameter for compatibility with newer Lean versions.
- [vendor/lean-sail](vendor/lean-sail/README.md) uses the free monad interface for concurrency events as modified by xv6iris.
