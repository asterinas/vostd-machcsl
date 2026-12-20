# vostd-machcsl

This repository provides Lean infrastructure for verifying the memory safety of [Asterinas OSTD](https://github.com/asterinas/asterinas/tree/main/ostd) at the machine-code level. It combines the Sail RISC-V model with Iris proofs about registers, memory, and page tables. It does not include a kernel image or a proof of OSTD itself.

## Build and test

Install elan and Git. Lake downloads Iris, Batteries, Qq and lean-sail on the first build. The generated Lean files are included, so normal builds need no Sail compiler, RISC-V toolchain or kernel ELF.

```sh
lake build
lake test
lake build LeanRV64D SailTest
```

- `lake build` checks the [MachCSL library](MachCSL.lean) and the complete ArchSem V2 model.
- `lake test` checks the [boot memory, RAM bounds and decoder proofs](Tests/Smoke.lean), [ArchSem regression tests](Tests/ArchSem.lean) and [LR/SC tests](Tests/LRSC.lean).
- `lake build LeanRV64D SailTest` checks every module of the model and the tests shipped by lean-sail.

The [toolchain](lean-toolchain) tracks `leanprover/lean4:stable`. The build was tested with Lean 4.37.1 and [iris-lean v4.37.1](https://github.com/leanprover-community/iris-lean/tree/2875e0dfa76ed81e71d0df8cdd04973b96c711b1/Iris). [lake-manifest.json](lake-manifest.json) pins dependency revisions. To reproduce the build after `stable` changes, use `lake +leanprover/lean4:v4.37.1 build` and `lake +leanprover/lean4:v4.37.1 test`. Set `LEAN_NUM_THREADS` to limit parallelism on machines with little memory.

## ArchSem V2

Use `import MachCSL` for the proof library. The root project has one RISC-V model, [LeanRV64D](model/Lean_RV64D/LeanRV64D.lean). The [machine semantics](MachCSL/Lang.lean) store an `LeanRV64D.SailM` computation directly in each hart. The [Iris rules](MachCSL/Wp.lean) use `swp` for these computations. Register ownership, memory accesses, devices, DMA, power cycling and [adequacy](MachCSL/Adequacy.lean) all use this same machine.

- [MachCSL.ArchSem](MachCSL/ArchSem.lean) exposes `initHart`, `cycle` and [Iris rules for generated RAM operations](MachCSL/ArchSem/Memory.lean). The [decoder bridge](MachCSL/DecodeBridge.lean) connects the Sail decoder to the machine and supervisor configurations.
- The [boot interpreter](MachCSL/BootRun.lean) runs the [generated initialization and architectural reset](MachCSL/ArchReset.lean) on one register file. [bootRun_succeeds](MachCSL/BootReset.lean) proves that the concrete initial file `bootSeed` works for all eight harts. The power-on relation allows **any** initial file whose run succeeds. [bootFacts_resetRegsRun](MachCSL/BootRunFacts.lean) derives the reset guarantees shared by all such runs. The interrupt register values in the concrete witness rely on their initial values.
- [Pte](MachCSL/Pte.lean) proves how an S-stage walk updates accessed and dirty bits. [PtTree](MachCSL/PtTree.lean) and [KptInv](MachCSL/KptInv.lean) describe the page table and its invariant. The supervisor translation rules cover [shared](MachCSL/WpPtWalk.lean) and [owned](MachCSL/WpPtWalkOwned.lean) page tables.
- [UCycleSwp](MachCSL/UCycleSwp.lean) connects user-mode execution to Iris. [Tactics](MachCSL/Tactics.lean) supports symbolic execution of the generated Sail code.

The tests check reset and the pinned hardware configuration on all eight harts, an ADDI cycle, and a store followed by a load. They also run the generated supervisor-mode Sv39 walker over three levels. A fetch must set the accessed bit before fetching ADDI from the translated address. A store to another page must set both accessed and dirty bits before writing data. A fetch from a non-executable page must raise an instruction page fault. These are single-hart traces checked by the Lean kernel. The separate `wp_addi` proof combines physical fetch, decode, execution and ownership of the updated register in Iris.

## Regenerate the V2 model

| Component | Revision | Role |
| --- | --- | --- |
| [rems-project/sail](https://github.com/rems-project/sail/tree/e2275f8877e82c6d9ca1039d8ee1559603ea80a7) | `e2275f88` (reports 0.20.3) | Compiler and Lean backend used during generation |
| [rems-project/lean-sail](https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9) | `v10` at `e4745c82` | Lake dependency providing the Lean runtime and ArchSem interface |
| [riscv/sail-riscv](https://github.com/riscv/sail-riscv/tree/63268e3e764eba0fb5b2ae508a1ef15f25d35b33) | `63268e3e` | RISC-V ISA and privileged architecture definitions |

Use Linux or WSL with Bash, curl, tar, GNU patch, Z3, Python 3 and an active OCaml 4.14+ opam switch. Install the OCaml dependencies in that switch, then run the check from the project root.

```sh
opam install dune dune-site menhir ott zarith linksem yojson pprint
bash tools/regen_sail_model.sh --check
```

[The generator](tools/regen_sail_model.sh) verifies the source archives, builds Sail and its Lean backend in a temporary directory, and applies the [configuration](model/sail-config-rv64d.json) and [module list](model/sail-modules.txt). `--check` compares the result with the working tree. Omit it to update [model/Lean_RV64D/LeanRV64D](model/Lean_RV64D/LeanRV64D/) and [model/Lean_RV64D/LeanRV64D.lean](model/Lean_RV64D/LeanRV64D.lean), then run `lake build` and `lake test`. Set `SAIL_CACHE` to choose the archive and solver cache directory.

[The installer](tools/install_model.py) scopes the upstream externs to `LeanRV64D`, installs the [platform hooks](model/PlatformHooks.lean), connects parked harts to the [live reservation state](docs/lr-sc.md), refines two ranks in the termination measure of `currentlyEnabled`, and removes an unused termination annotation on a nonrecursive page-walk specialization. Sail warns about flags for other backends and incomplete matches for vector cases such as `Ext_Zvabd` and `FVFMATYPE`. Vector execution is disabled in this configuration.

## Platform and proof assumptions

- The reference machine uses eight harts, 128 MiB of RAM at `[0x80000000, 0x88000000)`, reset at `0x80000000` and the [TSO memory model](MachCSL/TsoMem.lean). Review the memory and privilege assumptions before changing boards or targeting RVWMO.
- [BootImage](MachCSL/BootImage.lean) represents a loaded image as a function from physical addresses to bytes. Use `BootImage.ofBytes` for a contiguous segment. The V2 theorem `MachCSL.riscvPowerAdequacy` is conditional. A client must supply its [kernel map](MachCSL/KMap.lean) and discharge the boot, resource, crash and trace obligations.
- [The event semantics](MachCSL/Lang.lean) accept untagged memory requests. Address announcements and cache, TLB, translation and exception notifications leave the shared state unchanged. Unhandled Sail errors have no successor.
- The [LR/SC model](docs/lr-sc.md) tracks one eight-byte physical reservation set per hart and checks SC at the memory write event. Terminal writes have no effect, terminal reads are unsupported, and random bits use finite choice.
- [RiscvExtras](model/Lean_RV64D/LeanRV64D/RiscvExtras.lean) contains external floating-point declarations. The full instruction dispatcher occurs in the hart semantics, so `#print axioms` reports these declarations for both `riscvPowerAdequacy` and `wp_read_ram`. The reset and decode examples checked by `lake test` depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Origins

The original proof library comes from the [Lean branch of mit-pdos/xv6iris](https://github.com/mit-pdos/xv6iris/tree/5cb9df992c45829f6210b3e4176962d7b7a4c408). The port excludes the kernel ELF, fixed kernel offsets, xv6-specific data layouts and the `Xv6` proof library. Commit `89d5d86` contains the earlier V1 proofs and the model generated from [zeldovich/sail-riscv](https://github.com/zeldovich/sail-riscv/tree/070832a1e4b086f0c6f7635de54cc2b4cfd66993).
