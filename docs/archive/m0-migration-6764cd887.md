# M0 migration to Asterinas 6764cd887

The proof baseline is `68b7239d585e92897a3da62367df6afe012cdb21`.
This report compares the clean OSTD revisions used to build the two ELF files.
The [proof guide](../m0.md) describes the safety theorem and its boundaries.

## Build and timing

| Input | Previous image | Migrated image |
| --- | --- | --- |
| Asterinas | [2a18de486](https://github.com/asterinas/asterinas/tree/2a18de486f6d30b05f9d6a6cd2d284f21d7ebc17/ostd) | [6764cd887](https://github.com/asterinas/asterinas/tree/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd) |
| ELF bytes | 1,036,856 | 1,036,528 |
| ELF SHA-256 | `fd80a3f350dc09805f8e41567dd7e3fa94eb36657b4ea729190acebcd6d2570a` | `e9881bdc0a567b7708310b0240b35af3783401c3f94a4cf78203437ae5a76c0c` |
| OSDK wrapper Cargo.lock SHA-256 | `d6657e3f8bc1eb8774b272cfdeb84d414b47b9a185871e82697108afad1b7b5d` | `0ad97b47aa5ad764a5c56456db6586c8a9edc88ef36d1f4c369a15a32b2c5f65` |

Both builds used Cargo OSDK 0.19.0, Rust `nightly-2026-11-16`, the
`riscv64imac-unknown-none-elf` target, OSTD's default features and the
same M0 client. The migrated build ran in WSL using
`python3 tools/build_m0.py --asterinas /var/tmp/m0-6764cd88-asterinas`
against a clean checkout outside the proof repository. This kept local
work on Asterinas out of the measurement. The build produced
`.lake/m0/m0.elf` and `.lake/m0/build.json`.

The local `upstream/main` reference advanced to `bc0ae69cd` while
verification ran. The three later commits affect only `kernel/core/`.
The Git tree IDs for `ostd/` and `osdk/` still match `6764cd887`.
All counts here use the pinned build revision.

The wrapper resolved 88 package versions, down from 89. Six packages
changed versions and `uefi-raw` disappeared from the lockfile. The
absolute OSTD dependency path also changed. Rust source paths, crate
hashes and dependency resolution can affect symbol names and link order.
The ELF diff therefore measures both builds as delivered. It cannot
isolate the effect of changing only the OSTD source.

The build took **78 seconds** from 15:06:11 to 15:07:29 on 2026-12-29
(UTC+08:00). Total wall time from `2026-12-29T15:04:28.821+08:00` through
`2026-12-29T21:06:25+08:00` was **6:01:56**. This includes preparing the checkout,
compiling the kernel, inspecting both images, changing proofs, rebuilding
Lean dependencies and checking the result. Parallel tasks count once.
The Lean build continued while the interactive session was interrupted.
Lake reported 7,987 seconds for `Verification.M0.Boot` during this run.
Elapsed time includes waiting for builds and is not a measure of CPU time
or active editing time.

## Source and machine code

`git diff --numstat 2a18de486 6764cd887 -- ostd/` reports 13 files,
**+217 / −143** (360 changed lines, net +74). The 12 files under
`ostd/src/` account for +216 / −142, including the test changes.
The remaining file is under `ostd/libs/`. The RISC-V architecture
directory alone accounts for +7 / −8. These are repository source
counts across architectures.

| Executable section | Previous rows | Migrated rows | Added | Removed |
| --- | ---: | ---: | ---: | ---: |
| `.boot` | 1,034 | 1,034 | 5 | 5 |
| `.ap_boot` | 24 | 24 | 4 | 4 |
| `.text` | 70,321 | 70,248 | 31,727 | 31,800 |
| **Total** | **71,379** | **71,306** | **31,736** | **31,809** |

The `.text` section shrank from 207,534 to 207,358 bytes. Each row is a
single disassembly record from `llvm-objdump -d -M no-aliases` (LLVM
23.1.5), using its default handling of zero runs. This includes compressed
instructions and any disassembled padding. Headers, labels and omitted
zero runs do not contribute rows. For each section, compare the hex
instruction words in order, one per line, with
`git diff --no-index --numstat --diff-algorithm=myers --no-indent-heuristic`.
Dropping PCs removes address-column noise. Encoded immediates and function
reordering still affect the diff. Comparing only mnemonic sequences gives
+18,820 / −18,893 across the same sections.

### Instructions in the verified prefix

The [coverage exporter](../../tools/m0_coverage.lean) provides a second
comparison that is less sensitive to function order. It needs only the
proof through `M0.Memory.FrameMeta`. On the one-hart path through the
first formatting call, the two exports have the same 30 phases.
Compare each phase separately in its exported order, retaining the low
`8 × width` bits of `fetch_word_le` as one hex word per row. This avoids
counting a change to the next instruction as a change to a compressed
instruction. The same Myers diff gives **+327 / −286**. The logger phase
grew from 48 to 90 distinct PCs, and the kernel initialization calls fell
from 27 to 26. The other 28 phases kept their lengths. The net change
in this prefix is therefore **+41**. The prefix is a subset of the ELF,
so these numbers do not add to the full disassembly diff.

## Lean changes

| Scope | Before | After | Files touched | Added | Removed | Added + removed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| M0 outside the generated files | 141,341 | 141,960 | 375 | +3,330 | −2,711 | 6,041 |
| Verification | 9,626 | 9,665 | 8 | +104 | −65 | 169 |
| M0 generated files | 8,942 | 9,178 | 21 | +1,262 | −1,026 | 2,288 |
| **M0 and Verification** | 159,909 | 160,803 | 404 | +4,696 | −3,802 | 8,498 |
| MachCSL | 80,244 | 80,244 | 0 | +0 | −0 | 0 |
| **Including shared MachCSL** | 240,153 | 241,047 | 404 | +4,696 | −3,802 | 8,498 |
| M0 regression tests | 4,118 | 4,148 | 17 | +117 | −87 | 204 |
| Other tests | 1,092 | 1,092 | 0 | +0 | −0 | 0 |
| Lean tools | 481 | 645 | 2 | +178 | −14 | 192 |

The M0 subtotal covers `M0.lean`, `M0/` and `Verification/`,
including optional Lean checks. Physical lines include comments and blank
lines. The table groups the files marked as generated by tools at the
baseline, and new generated files, separately. The existing
`M0/Code/Blocks/Bindings.lean` became generated in this migration. Its
five added and four deleted lines stay in the original category so each
row reconciles to the baseline. The M0 files outside the generated group
and the Verification files account for **6,210 changed lines**. Counts use
`git diff --numstat --no-renames 68b7239d -- '*.lean'` plus all lines of
new untracked Lean files. Tests, shared MachCSL, tools, documentation,
generated Sail code and Lake dependencies are outside the M0 subtotal.

## What changed in the proof

* The high-half AUIPC moved from `0xffffffff8025e1a2` to
  `0xffffffff80261638`. The Ziccif fetch trace changed from two halfwords
  to one aligned word. The Sail checkpoint checks the exact addresses
  and widths for the corresponding alignment. The ISA model is unchanged.
* OSTD now initializes the command line through a Once cell. The new path
  checks its initial state, observes acquisition, follows initialization
  and uses the published value when setting the log level. The
  common logger and selection path to the CPU loop grew from 53 to 59
  replay blocks in these five fixtures. They share one independently
  checked expectation for this part of the path. The CPU-local
  and page-table proofs continue from the resulting state.
* The CPU count and linked-list ID now lie on the other side of several
  already-written globals. The boot proof reserves their own memory span.
  The CPU-local copy proof locates fields by symbol and handles the
  current CPU ID in either half of an aligned doubleword. It transports
  memory separation through the low and high allocation paths.
* PC-relative loads, calls and address materialization use symbol pairs or
  decoded immediates. FDT certificates use shared anchors for the string
  pool and extension table. Stable function ordering in the block
  generator keeps unrelated block IDs stable across this relink.
* Snapshots for AP failure and formatting paths are generated from the
  same ELF as the main snapshots. Every used range remains subject to the
  linked-image checks. Changed function bodies, altered control flow and
  reordered independent tables may still require new proofs.
* The instruction cover is constructed from fetched PCs. Lean checks that
  the proposed ranges cover every fetch and stay within free memory.
  Special replay blocks are checked by address and implementation so
  their relative link order is immaterial. The scan accepts two disjoint
  spans that touch, including the zero-width read at their common endpoint.
* The 32-bit and 64-bit FDT readers have independent symbol bindings. ISA
  probes are grouped by their relocated addresses. The two CPU-local
  fields used for the AP hart ID and flush operations have independent
  doubleword offsets. The single-hart CPU ID proof also checks its byte
  offset within the word.
* The kernel page-table setup frame shrank from 432 to 416 bytes. The
  proof reads frame sizes and source-line operands from decoded
  instructions and carries two previously saved registers through the
  earlier call. The logging proof extracts the INFO pointer from the ELF
  table and shares an ending contract between callers. Stack offsets
  reduce after selecting the caller, keeping symbolic stack writes small.
* The page-table borrow proof separates writes from the tracking word
  and allocator record individually. The lock and tag can lie between
  them. The walker computes its cursors and PTEs using the linked page
  table addresses.

## Validation

The regeneration checks cover 133 symbol selectors, 157 snapshot ranges,
the early Rust trace and nine Lean modules for the replay table. The
candidate interpreter reaches the first formatting call on all five
inputs. The following counts measure distinct PCs through that call, with
the 478-PC prefix included. They do not count the full initialization
proof or imply coverage of every branch.

| Enabled harts | Previous | Migrated |
| --- | ---: | ---: |
| 1 | 4,391 | 4,432 |
| 2, 4 or 8 | 4,557 | 4,598 |
| 3 (sparse IDs) | 4,562 | 4,603 |

The separate [descriptor regression](../../Tests/M0/Descriptors.lean)
counts an additional 625 distinct PCs across logging, allocation,
descriptor initialization and the boot page-table walk. This raises its
one-hart total from 5,016 to 5,057. The regression covers selected paths. The project does not
report a union of all instructions reached by all theorems.

The default build and test suite passed, along with `Verification.M0`
and the `Handoff`, `Property`, `Configs` and `Pools` regressions. The
[artifact audit](../../Verification/M0/Audit.lean) checked 603 declarations.
Its largest Sail dependency set still has 67 externs. The main launch
theorems pass the [dependency check](../../Verification/M0.lean) against
`Runtime.fromCertifiedStub`. They add no new client axioms or `sorryAx`.
A separate `Lean.collectAxioms` run reported 3 standard axioms, 67
Sail declarations and 18 inherited MachCSL native bit-vector results for
both `checkedKernelSafety` and `hardwareKernelSafety`. The optional
`checkedResetSafety` corollary uses 21 such bit-vector results.
The separate configuration regressions retain their existing native
prefix checks. The four unused-tactic warnings correspond to alternative BSS
placements that are unnecessary for this link order.

`lake lean tools/verify_m0.lean` checked the rebuilt ELF and the one-hart,
128 MiB `virt.dtb`. A second invocation with `M0_TARGET_DTB` set to the
local `case-hart4095.dtb` fixture checked the supervisor path with hart
ID 4095. That ID requires at least 4,096 hardware hart slots. The optional
reset stub works for the default fixture and cannot encode the high-ID
request with this firmware reservation.

In both cases the supervisor handoff uses a 2 MiB firmware reservation
and DTB address `0x84147000`. The proof covers initialization of all 32,768 frame
descriptors and reaches `pools::alloc` at `0xffffffff802536ce` with a
32 KiB refill request for the kernel page-table cache. The allocator's
response, entry into the client loop, and concurrent execution of other
harts remain outside this result. The [proof guide](../m0.md#proof-boundaries)
lists earlier stopping points for other configurations.
