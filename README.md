# vostd-machcsl

This project aims to prove memory safety properties of [Asterinas OSTD](https://github.com/asterinas/asterinas/tree/main/ostd)
at the level of linked RISC-V machine code. It combines the Sail RISC-V
instruction model, MachCSL's concurrent machine semantics and Iris proofs
in Lean 4.

**Current scope.** [M0](docs/m0.md) builds a minimal RV64 kernel against a
local OSTD checkout. The [parameterized Iris proof](M0/Runtime/Reloc/Certified.lean)
follows one selected hart from reset through Sv48 setup, BSS clearing,
device tree parsing, allocator initialization and CPU-local storage setup.
It reaches the call to `core::fmt::write` during
[frame metadata initialization](docs/m0.md#frame-metadata).

The [four QEMU inputs](docs/m0.md#multi-hart-and-ram-checks) use the same
ELF. The single-hart run covers **4,391 distinct kernel PCs**. The 2, 4
and 8-hart runs each cover **4,557** and include allocation and copying
for secondary harts. A synthetic 96 MiB input with enabled IDs 0, 2 and 3
also exercises the CPU status rejection branch. Only the boot hart
executes. The independent
[reference proof](M0/FrameMeta.lean) still checks the single-hart path,
and the concrete Sail trace covers the first 68 kernel instructions.

The [file certificate](docs/m0.md#boot-proof-from-file-certificates)
connects the 478-PC prefix to the formatting call. Lean checks the
linked instructions for device tree lookup, publication of six memory
regions, CPU extension detection, allocator and logger initialization,
[processor counting](M0/Runtime/Reloc/Boot.lean) and CPU-local copies.
No successful replay is assumed. The same certificate works for every
enabled boot hart and [admissible DTB placement](docs/m0.md#dtb-placement).
The [allocator proof](docs/m0.md#early-allocator-ranges) covers RAM
ending below, at or above 4 GiB. [Two-hart regressions](tools/verify_m0_pools.lean)
with 4, 8, 128 and 512 GiB of visible RAM reach **4,577 distinct kernel PCs**
for the high DTB placements in the example table. The AP copy loop still
requires low memory. Frame descriptors can use either pool.

A [separate MachCSL proof](M0/Runtime/Metadata/DescriptorPath.lean)
starts after the logging call returns. It covers allocation and initialization
of every tracked frame descriptor within the bootstrap linear map.
The logging call itself remains open.

The [layout and relocation contracts](docs/binary.md#layout-and-relocation)
let the linked image instantiate proofs of BSS clearing, aligned copies,
record initialization and nested calls. The reset theorem still needs a
continuation and allows unbounded atomic retries. Reaching
[`kernel_main`](docs/ostd-roadmap.md) remains open.

## Build and test

With Git and [elan](https://github.com/leanprover/elan) installed, run
these commands from the repository root. Lake fetches the Lean dependencies
on the first build. The generated RISC-V model is checked in, so these
checks require no Sail compiler, RISC-V toolchain or kernel image.

```sh
lake build
lake test
lake build LeanRV64D SailTest
```

| Command | What it checks |
| --- | --- |
| `lake build` | The [MachCSL library](MachCSL.lean), the [M0 loader and rules](M0.lean) and all modules of the [generated RV64D model](model/Lean_RV64D/LeanRV64D.lean). |
| `lake test` | The project's [boot and decoder proofs](Tests/Smoke.lean), [ArchSem tests](Tests/ArchSem.lean), [LR/SC tests](Tests/LRSC.lean) and [ELF fixtures](Tests/M0.lean). |
| `lake build LeanRV64D SailTest` | The generated model and the upstream test suite from lean-sail. |

The [toolchain](lean-toolchain) tracks `leanprover/lean4:stable`.
[lake-manifest.json](lake-manifest.json) pins the dependencies, including
[iris-lean v4.37.1](https://github.com/leanprover-community/iris-lean/tree/2875e0dfa76ed81e71d0df8cdd04973b96c711b1/Iris).
To reproduce the tested build after `stable` changes, use
`lake +leanprover/lean4:v4.37.1 build` and
`lake +leanprover/lean4:v4.37.1 test`. Set `LEAN_NUM_THREADS` to limit
parallelism on machines with little memory.

## Check an OSTD kernel

Put the path of an existing Asterinas checkout on one line in the ignored
file `.asterinas-path`, or set `ASTERINAS_DIR`. Then run the following
from this repository. On Windows the build uses WSL and verification runs
on the Windows host.

```sh
python tools/build_m0.py --verify
```

See [M0 build instructions and assumptions](docs/m0.md) for toolchain setup,
artifact paths and the exact scope of the checks. The command re-reads the
linked ELF on every invocation. Supply `.lake/m0/virt.dtb` to check the
device-tree search against a real input. Without it the continuous artifact
check stops at the start of the early boot information builder. The regular
Lake tests use embedded fixtures. For the supported QEMU layout, run
`lake env lean -j2 -M 8000 tools/verify_m0_file.lean` to check both entry
paths to `fmt::write` in the Lean kernel. The [file checker](docs/m0.md#deriving-a-boot-proof-from-the-files)
derives the CPU traversal, ISA branches and search lengths from the DTB.
One [template proof](docs/m0.md#reusing-a-boot-proof-across-ram-configurations)
covers changes to both RAM fields, hart IDs and the timebase under the launch
constraints. The [ISA loop induction](docs/m0.md#reusing-the-cpu-traversal)
covers every nonempty subset of enabled CPUs in a checked layout.
The [CPU count proof](M0/Runtime/Reloc/Family/Choices/Route.lean) checks
both status outcomes once, so each selection needs only its launch checks.
For matching QEMU layouts the [CPU traversal](docs/m0.md#reusing-the-cpu-traversal)
shares instruction proofs across node counts for the `/cpus` and `/memory`
lookups, CPU enumeration, ISA detection and the CPU and topology loops
inside five other tree searches. Each new layout still requires byte and
state checks and verification of the instructions between loops.
`tools/verify_m0_args.lean` retains the general trace checker.
Each boot theorem concerns one selected boot hart.
After generating the four DTBs in
[the configuration guide](docs/m0.md#multi-hart-and-ram-checks), run
`lake env lean -M 8000 tools/verify_m0_configs.lean` for the cross-board checks.

See [Proving machine code from an ELF](docs/binary.md) for the two ways
to decode a code range, the symbolic execution tactics and the function
contract used by the M0 `memcpy` proof.

## RV64 paging

Choose a [`PagingMode`](MachCSL/Paging.lean) when constructing a page
table or stating a translation proof. For example, `KTier.paged .sv48`
selects four levels for the supervisor, and `PagingMode.sv48.satp root`
encodes the matching CSR with ASID zero. The original `KTier.kpt` denotes Sv39.

| Mode | `satp.MODE` | Levels | VPN bits | Sign bit of a canonical address |
| --- | ---: | ---: | ---: | ---: |
| Sv39 | 8 | 3 | 27 | 38 |
| Sv48 | 9 | 4 | 36 | 47 |
| Sv57 | 10 | 5 | 45 | 56 |

[Mixed-size tables](MachCSL/Superpage.lean) use 44-bit physical page
numbers and support 4 KiB, 2 MiB and 1 GiB leaves in all three modes,
512 GiB in Sv48 and Sv57, and 256 TiB in Sv57. A leaf at level `l` must
have `9 * l` low PPN bits clear. The walk replaces those bits with the
corresponding VPN bits. The TLB preserves the PTE base and applies the
mask to the current VPN on every hit.

| Table | Entry point | Guarantee |
| --- | --- | --- |
| Shared kernel | [`swp_translateAddr_kpt`](MachCSL/WpPtWalk.lean) | The shared invariant covers aligned RX/RW leaves, concurrent A/D updates, retries and TLB fills. |
| Owned supervisor | [`swp_translateAddr_page_own`](MachCSL/WpSuperpage.lean) | Pointer ownership stops above the leaf. The walker can update the owned leaf. |
| Temporary OSTD mapping | [`swp_translateAddr_boot`](MachCSL/WpBootPage.lean) | The supervisor RWX leaf with flags `0xcf` already has A and D set. Fractional ownership is reusable across the whole leaf. Ordinary kernel permissions stay RX/RW. |
| User | [`utr_translateAddr_pages_ok` and `utr_translateAddr_pages_err`](MachCSL/UPageTranslate.lean) | Translation handles hits, misses, A/D re-walks and faults for ordinary leaves with `N = 0`. [`userPagePost_preserves`](MachCSL/UPageAfter.lean) relates the resulting memory and TLB to the updated tree. |

The shared map publishes the effective PPN for each 4 KiB VPN. Keep the
aligned base in the actual PTE. [Compatibility lemmas](MachCSL/KptPageFacts.lean)
recover the original TLB invariant for a tree of 4 KiB leaves.

For high canonical addresses use `swp_translateAddr_canonical` and the
[fetch and data rules](MachCSL/WpSmodeSatpU.lean). The original
`wordPointsTo` and identity-mapped boot resources still assume low addresses.

## Follow one instruction through the proofs

The four bytes below encode `addi a0, zero, 1` in little-endian order.
This example proves that every hart can fetch the instruction word
`0x00100513` from the initial memory image. After `lake build`, save the
snippet as `Example.lean` and run `lake env lean Example.lean`.

```lean
import MachCSL

open MachCSL

private def image : BootImage :=
  .ofBytes ramBase #[0x13, 0x05, 0x10, 0x00]

example (σ : MState) (h : bootFacts image σ) (cpu : CPU) :
    σ.mem.readBytes (ifetchAgent cpu) 0 0x80000000#64 4 0x00100513#32 := by
  intro j hj
  rw [h.read]
  match j with
  | 0 | 1 | 2 | 3 => decide +kernel
  | _ + 4 => omega
```

[Tests/Smoke.lean](Tests/Smoke.lean) constructs a boot witness and checks
the Sail decoder on this word. [Tests/ArchSem.lean](Tests/ArchSem.lean)
then gives two ways to reason about execution.

- `first_step` supplies the instruction to a reset hart and checks that
  `a0` becomes `1` and the PC advances to `0x80000004`.
- `wp_addi` proves an Iris rule for physical fetch, decode and execution.
  The caller gets back ownership of `a0` with its new value.

For a concurrency example, see [`competing_harts`](Tests/LRSC.lean).
Two harts reserve the same bytes. The first successful store-conditional
invalidates the other hart's reservation even when it writes back the
original value.

## How Sail connects to MachCSL

Each hart carries a suspended `LeanRV64D.SailM` computation. When Sail
requests a register or memory operation, MachCSL determines the allowed
responses and state changes. The hart resumes with the response. Other
harts and devices can take steps between events of the same instruction.

| Layer | Where to start |
| --- | --- |
| Instruction execution | [ArchSem](MachCSL/ArchSem.lean) exposes `initHart` and `cycle`. [RAM rules](MachCSL/ArchSem/Memory.lean) connect Sail's generated memory operations to ArchSem events. |
| Concurrent machine | [Lang](MachCSL/Lang.lean) defines `MState`, `evStep`, `hartStep` and the Iris language step `primStep`. [TsoMem](MachCSL/TsoMem.lean) defines byte histories, visibility and fences. [Fabric](MachCSL/Dev/Fabric.lean) routes device accesses. |
| Memory ownership | [Resources](MachCSL/Resources.lean) relates machine state to Iris resources. [Ctx](MachCSL/Ctx.lean) defines byte ownership and [Wp](MachCSL/Wp.lean) defines `swp` for Sail computations. |
| Address translation | [KptInv](MachCSL/KptInv.lean) describes the kernel page-table invariant. The supervisor rules cover [shared](MachCSL/WpPtWalk.lean) and [owned](MachCSL/WpSuperpage.lean) page tables. |
| Symbolic execution | [Tactics](MachCSL/Tactics.lean) supports proofs over generated Sail code. [UCycleSwp](MachCSL/UCycleSwp.lean) connects the user-mode walker to Iris. |
| Linked machine code | [Binary](MachCSL/Binary/) loads ELF segments, resolves symbols and connects Sail decoding to Iris. [Tactic](MachCSL/Tactic/) builds instruction lists and steps through supplied paths. |

## Scope of the guarantees

[`riscvPowerAdequacy`](MachCSL/Adequacy.lean) is a conditional theorem.
Given a loaded [BootImage](MachCSL/BootImage.lean), a [kernel map](MachCSL/KMap.lean)
and proofs of the boot, resource, crash and trace obligations, it establishes
that reachable threads can step and that the client's trace predicate holds
under every schedule allowed by the model. Each kernel must specify the
safety properties it needs and discharge those obligations.

- **Machine.** The reference board has eight harts, 128 MiB of RAM at
  `[0x80000000, 0x88000000)` and a reset vector at `0x80000000`. The
  [board parameter](MachCSL/MachineConfig.lean) selects hart count and
  one page-aligned RAM bank. [Reset](MachCSL/ArchReset.lean), the
  scheduler, devices and the Iris proofs use that same board. The
  [configuration checks](docs/m0.md#machine-capacity-and-boot-configuration)
  include a 256 MiB board. The current PLIC window covers both interrupt
  contexts of every hart for up to 256 harts. The
  [runtime checks](M0/Runtime/Selection.lean) read enabled CPU IDs and
  one RAM bank from the supplied DTB. The physical machine can have
  additional slots and RAM outside that description.
  The proofs use MachCSL's TSO model.
  Refinement to RVWMO remains open.
- **Reset.** [Power-on](MachCSL/Lang.lean) allows any initial register
  file for which [initialization and reset](MachCSL/ArchReset.lean) succeed.
  [`bootRun_succeeds`](MachCSL/BootReset.lean) proves success for a
  concrete seed at every hart index for any hart count. [`bootFacts_resetRegsRun`](MachCSL/BootRunFacts.lean)
  gives the guarantees shared by all allowed runs. As
  [`reset_nonzero_interrupts`](Tests/ArchSem.lean) shows, some bits of
  `mie` and `mideleg` depend on the initial register file.
- **Memory events.** Requests carry zero tag bits. The [LR/SC model](docs/lr-sc.md)
  tracks one eight-byte physical reservation set per hart. SC checks the
  reservation at the memory write event. Address announcements and cache,
  TLB, translation and exception notifications leave shared state unchanged.
- **Platform hooks.** [Terminal writes](model/PlatformHooks.lean) have no
  effect, terminal reads are unsupported and random bits use finite choice.
  Unhandled Sail errors have no successor.
- **Axioms.** The instruction dispatcher depends on [external floating-point
  declarations](model/Lean_RV64D/LeanRV64D/RiscvExtras.lean). `lake test`
  reports these dependencies for `riscvPowerAdequacy` and `wp_read_ram`
  via `#print axioms`. The reset and decode examples depend only on
  `propext`, `Classical.choice` and `Quot.sound`.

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

[The generator](tools/regen_sail_model.sh) verifies the source archives,
builds Sail and its Lean backend in a temporary directory, then generates
Lean code using the [board configuration](model/sail-config-rv64d.json)
and [module list](model/sail-modules.txt). Set `SAIL_CACHE` to choose the
archive and solver cache directory.

[The installer](tools/install_model.py) scopes upstream externs to
`LeanRV64D`, installs the [platform hooks](model/PlatformHooks.lean) and
connects parked harts to live reservations. It also refines two ranks in
the termination measure of `currentlyEnabled` and removes an unused
termination annotation on a nonrecursive page-walk specialization.

`--check` compares the result with the model in the working tree. Omit it to update
[the generated files](model/Lean_RV64D/), then run `lake build` and
`lake test`. Sail may warn about flags for other backends and incomplete
matches for vector cases such as `Ext_Zvabd` and `FVFMATYPE`. This
configuration disables vector execution.

## Origins

The proof library comes from the [Lean branch of mit-pdos/xv6iris](https://github.com/mit-pdos/xv6iris/tree/5cb9df992c45829f6210b3e4176962d7b7a4c408).
The port excludes the xv6 kernel ELF, fixed offsets, kernel-specific data
layouts and the `Xv6` proof library. Commit `e5ac236` contains the V1
proofs and the model generated from [zeldovich/sail-riscv](https://github.com/zeldovich/sail-riscv/tree/070832a1e4b086f0c6f7635de54cc2b4cfd66993).
