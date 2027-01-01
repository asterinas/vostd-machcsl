# vostd-machcsl

This project uses Lean 4 and Iris to verify memory safety properties of
[OSTD](https://github.com/asterinas/asterinas/tree/main/ostd) in a linked
RISC-V kernel. Sail defines instruction execution. MachCSL supplies the
concurrent machine model and the rules for proving properties of its code.

[**M0**](docs/m0.md) starts at the ELF's supervisor entry `_start`.
[`checkedKernelSafety`](Verification/M0.lean) follows one boot hart through
Sv48 setup, device tree parsing, early allocation and frame metadata
initialization. A separate test firmware proof covers machine-mode startup.
On the ordinary path the proof populates the buddy allocator and constructs
the permanent Sv48 root. It accounts for the root, 256 child tables and
seven remaining cached pages. On the vacant path the
[direct-map proof](Verification/M0/DirectMap.lean) installs all leaves up
to the physical limit, using 1 GiB, 2 MiB and 4 KiB pages as needed.
It decodes the new Sv48 tables for every byte in this range and finds
an empty entry for each higher address in the same root slot.
After releasing the direct-map guards, the proof follows root slot 448
and maps the descriptor array. When that range finishes and two table
frames remain in the cache, it follows root slot 511, installs the
144 executable pages of this ELF and releases the kernel image cursor.
[The checkpoint](M0/Runtime/Kspace/Table/Boot/KernelStart/Final.lean)
also covers unfinished descriptor ranges and a short cache.
If the physical end is at least 512 GiB and construction succeeds, the
attempted 512 GiB mapping encounters an existing child and reaches `panic_fmt`.
[Other outcomes and open obligations](docs/m0.md#proof-boundaries)
include partial descriptor coverage and AP allocation across 4 GiB.
Whole-kernel safety remains a [longer-term goal](docs/ostd-roadmap.md).

## Build and test

Install Git and [elan](https://github.com/leanprover/elan). Run the following
commands from the repository root. Lake fetches [pinned dependencies](lake-manifest.json)
on the first build. The generated model and instruction snapshots are
checked in, so these targets work without a kernel image or Sail compiler.

| Command | Scope |
| --- | --- |
| `lake build` | [MachCSL](MachCSL.lean), [generic M0 proofs](M0.lean) and the [RV64D model](model/Lean_RV64D/LeanRV64D.lean) |
| `lake test` | [Boot and decode](Tests/Smoke.lean), [ArchSem](Tests/ArchSem.lean), [LR/SC](Tests/LRSC.lean) and [M0 fixtures](Tests/M0.lean) |
| `lake build LeanRV64D SailTest` | Generated model and upstream lean-sail tests |

The [toolchain](lean-toolchain) tracks Lean stable. To reproduce the tested
version, use `lake +leanprover/lean4:v4.37.1 build` and
`lake +leanprover/lean4:v4.37.1 test`. Set `LEAN_NUM_THREADS` to limit parallelism.

## Check an OSTD kernel

Put the path of a separate Asterinas checkout in the ignored file
`.asterinas-path` or set `ASTERINAS_DIR`. Run `python tools/build_m0.py --verify`.
With a device tree at `.lake/m0/virt.dtb` or a path set in `M0_ARGS_DTB`,
this checks the boot paths for that input. Without a default or selected
device tree it checks the ELF alone.

| Task | Guide |
| --- | --- |
| Build M0, generate a DTB and check a launch | [M0 setup](docs/m0.md#reproduce-the-checks) |
| Change RAM, CPU IDs, enabled CPUs or firmware reservation | [Launch inputs](docs/m0.md#checking-a-target-and-selecting-a-launch) |
| Find the top-level theorem and coverage numbers | [Proof boundaries](docs/m0.md#proof-boundaries) and [regressions](docs/m0.md#multi-hart-and-ram-checks) |
| Inspect instruction bytes or update proofs after relinking | [ELF and function contracts](docs/binary.md) |
| Plan the next OSTD proof | [Milestones](docs/ostd-roadmap.md) |

## How Sail connects to MachCSL

Each hart runs a suspended Sail computation. MachCSL handles register and
memory requests, then resumes the computation with the result. Other harts
and devices can step between events of one instruction.

| Layer | Where to start |
| --- | --- |
| Sail execution | [ArchSem](MachCSL/ArchSem.lean) and [RAM events](MachCSL/ArchSem/Memory.lean) |
| Scheduling, memory and devices | [Lang](MachCSL/Lang.lean), [TsoMem](MachCSL/TsoMem.lean) and [Fabric](MachCSL/Dev/Fabric.lean) |
| Iris rules | [Resources](MachCSL/Resources.lean), [byte ownership](MachCSL/Ctx.lean) and [Sail weakest preconditions](MachCSL/Wp.lean) |
| Machine code | [ELF and decoding](MachCSL/Binary/), [instruction tactics](MachCSL/Tactic/) and [symbolic execution](MachCSL/Tactics.lean) |

### Follow one instruction through the proofs

Start with [Tests/Smoke.lean](Tests/Smoke.lean) for the initial bytes of
`addi a0, zero, 1`. In [Tests/ArchSem.lean](Tests/ArchSem.lean), `first_step`
checks the new PC and register value, and `wp_addi` proves the Iris rule
for fetching, decoding and executing the instruction. For a two-hart
example, see [competing_harts](Tests/LRSC.lean).

## RV64 paging

[PagingMode](MachCSL/Paging.lean) selects Sv39, Sv48 or Sv57 with three,
four or five levels. M0 uses `KTier.paged .sv48`. The original `KTier.kpt`
selects Sv39. [Superpages](MachCSL/Superpage.lean) require the low `9 * level`
PPN bits to be clear. Translation fills them from the current VPN, including
on TLB hits.

| Table | Entry point | Guarantee |
| --- | --- | --- |
| Shared kernel | [`swp_translateAddr_kpt`](MachCSL/WpPtWalk.lean) | The shared invariant covers aligned RX/RW leaves, concurrent A/D updates, retries and TLB fills. |
| Owned supervisor | [`swp_translateAddr_page_own`](MachCSL/WpSuperpage.lean) | Pointer ownership stops above the leaf. The walker can update the owned leaf. |
| Temporary OSTD mapping | [`swp_translateAddr_boot`](MachCSL/WpBootPage.lean) | The supervisor RWX leaf with flags `0xcf` already has A and D set. Fractional ownership is reusable across the whole leaf. Ordinary kernel permissions stay RX/RW. |
| User | [`utr_translateAddr_pages_ok` and `utr_translateAddr_pages_err`](MachCSL/UPageTranslate.lean) | Translation handles hits, misses, A/D re-walks and faults for ordinary leaves with `N = 0`. [`userPagePost_preserves`](MachCSL/UPageAfter.lean) relates the resulting memory and TLB to the updated tree. |

See [atomic A/D updates](docs/atomic-pte-update.md) for the Sail patch
and [high-address rules](MachCSL/WpSmodeSatpU.lean) for canonical fetches
and data accesses.

## Scope of the guarantees

[`riscvPowerAdequacy`](MachCSL/Adequacy.lean) establishes that reachable
threads can step and the client's trace predicate holds for every modeled
schedule, given the boot, resource, crash and trace obligations. M0 still
has to discharge the [whole-machine obligations](docs/m0.md#assumptions-and-limits).

- **Machine.** [Board](MachCSL/MachineConfig.lean) selects a hart count and one
  RAM bank. The [boot configuration](docs/m0.md#machine-capacity-and-boot-configuration)
  can expose a subset of these resources. The memory model uses TSO.
  Refinement to RVWMO remains open.
- **Reset.** [Power-on](MachCSL/ArchReset.lean) admits initial register files
  for which Sail initialization and reset succeed. Some `mie` and `mideleg`
  bits [depend on the seed](Tests/ArchSem.lean). See the
  [shared reset facts](MachCSL/BootRunFacts.lean).
- **Memory and devices.** Memory requests use zero tag bits. [LR/SC](docs/lr-sc.md)
  uses an eight-byte physical reservation per hart. Cache, TLB, translation
  and exception notifications leave shared state unchanged.
  [Platform hooks](model/PlatformHooks.lean)
  ignore terminal writes, leave terminal reads unsupported and model random
  bits by finite choice. Unhandled Sail errors have no successor.
- **Proof dependencies.** The dispatcher references [floating-point externs](model/Lean_RV64D/LeanRV64D/RiscvExtras.lean).
  `lake test` reports the axioms of `riscvPowerAdequacy` and `wp_read_ram`.
  The [M0 audit](docs/m0.md#assumptions-and-limits) checks client proofs separately.

## Regenerate the ArchSem V2 model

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

[The generator](tools/regen_sail_model.sh) verifies the source archives
and uses the [configuration](model/sail-config-rv64d.json) and
[module list](model/sail-modules.txt). Set `SAIL_CACHE` for the archive
and solver cache. [The installer](tools/install_model.py) scopes externs,
installs platform hooks, connects parked harts to reservations and adjusts
termination annotations.

Omit `--check` to replace the generated files. Review the diff and rerun
the [build and tests](#build-and-test). This configuration disables vectors.

## Origins

The proof library comes from the [Lean branch of mit-pdos/xv6iris](https://github.com/mit-pdos/xv6iris/tree/5cb9df992c45829f6210b3e4176962d7b7a4c408).
The port excludes the xv6 kernel ELF, fixed offsets, kernel-specific data
layouts and the `Xv6` proof library. Commit `e5ac236` contains the V1
proofs and the model generated from [zeldovich/sail-riscv](https://github.com/zeldovich/sail-riscv/tree/070832a1e4b086f0c6f7635de54cc2b4cfd66993).
