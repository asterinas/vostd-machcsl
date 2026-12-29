---
name: m0-function-proofs
description: Extract reusable Lean Spec, Proof and Link modules for M0 OSTD RISC-V functions or loops, connect them to the real ELF and MachCSL continuation, and maintain the function migration list. Use when extending M0 machine-code verification or generalizing call-site-specific proofs.
---

# M0 function proofs

Use the repository root for the paths below. Locate the live checkpoint in `Verification/M0.lean` and its continuation in `M0/Runtime`. Check the disassembly against the selected ELF. A symbol may include multiple branches, so identify the exact entry, exit and branch coverage of the proposed contract.

## How to split the proof

- **Spec.lean** defines inputs, preservation of owned memory and registers, and the postcondition. Parameterize buffer contents, code and data locations, valid bank, return PC and caller frame where applicable. Express the contract with `MachCSL.Binary.Contract` for a mapped path. Use an explicit WP with the post-service configuration when a firmware call can change machine state. State the actual exit for a partial function.
- **Proof.lean** proves the contract by symbolic steps or induction over remaining data. Reuse `Early.Act.run`, `Early.run_pathIn`, `Replay.Program.embed` and existing framed rules. Prove the loop bound and all loads and stores. Derive caller-specific invariants at the call site. Keep ELF constants and the selected board out of reusable proofs.
- **Link.lean** binds the layout and checks decoded sites, including compressed instruction lengths, branches and AUIPC pairs. Use the image checks under `Verification/M0` for original ELF bytes, data literals and code windows. Supply live memory facts, invoke the proved contract, and carry its postcondition to the next checkpoint. A snapshot alone cannot establish any of these facts.

For code that changes an active page table, use `Binary.transition` with the actual incoming and outgoing mapping resources. Reuse `Mapped.Access`, `Early.run_pathWith` and `Replay.Program.embedTransition` on the intervening paths. Preserve the updated PTE contents and the TLB invariant in the continuation. The existing RSW proof applies only to changes of software bits with the child PPN and permissions preserved.

Run `lake build` and `lake test` for the generic modules, and `lake build Verification.M0` with the matching local ELF and DTB. Check for new axioms and stale coverage numbers. Update the queue with the actual proved scope and next uncovered branch. Keep changes to the kernel, Sail semantics or trust assumptions separate from proof refactoring.

## Required cleanup after every generalization

Before treating a generalization as complete, find every older specialized proof of the same behavior. Check whether it follows from the new theorem by instantiating its parameters and proving the original preconditions. Replace duplicate implementations immediately. Keep a thin specialization when it preserves a useful API or discharges actual caller obligations.

- Compare entry and exit PCs, branch coverage, memory ownership, saved registers, firmware state and assumptions. An implication in the wrong direction can weaken an existing guarantee.
- Search all consumers, including the reference proof, live boot path, fixtures and axiom audits. Prefer one execution theorem with projections for different observations. Derive facts already implied by a checkpoint when needed.
- Share board, firmware and fixture construction. Keep independent expected results, failing inputs, relocation checks, ELF validation and distinct machine branches. Drop examples that merely restate the theorem with no additional check.
- Rebuild the affected generic, reference and regression targets. Compare coverage and trust dependencies. If a specialization still proves a distinct case, record that case and the exact remaining gap in the queue.

## Existing contracts

| Scope | Reusable theorem and files | Limit |
| --- | --- | --- |
| OSTD supervisor entry | `M0/Runtime/Kernel/{Registers,Entry,Proof,Link}.lean`, `FileChecks.checkedKernelSafety` | Extend `Input.Flow` once for all firmware satisfying `Input.Firmware`. Keep the test stub and its encoding constraints in the reset link. Run `lake build +Verification.M0.Regression.Handoff` to check a board where the stub cannot run. |
| `SbiSerial::write_str` | `M0/Runtime/WriteStr/{Spec,Proof,Link}.lean`, `WriteStr.writeStr` | Whole function including empty slices, arbitrary return address and SBI results. `nonempty` specializes the ABI. Use `writeSlice` only when entering at the first ECALL. No physical output guarantee. |
| `LowerHex::fmt` digit conversion | `M0/Runtime/LowerHex/{Spec,Proof,Link,Slice}.lean`, `LowerHex.valid`, `Output.writer` | Any RV64 value after the input load through the call to `pad_integral`. Stores retire in reverse order. Preserve the stack suffix before forwarding it. |
| Range and logger | `M0/Runtime/PadIntegral/{Spec,Proof,Link}.lean`, `Format/{RangeResult,AfterRange,Resume}.lean`, `Format/{Epilogue,Unlock}/{Spec,Proof,Link}.lean` | `PadIntegral.valid` handles a positive argument, flags `0x62000020`, zero width and writer tail call. Both endpoints, dots, formatter returns, newline and serial release reach `frameMeta + 0x146`. Preserve the post-ECALL configuration. |
| Frame descriptors | `M0/Runtime/Metadata/Descriptor{Loop,Complete,Access,Path}.lean`, `Format/Descriptors.lean` | `Input.descriptorRunToBoundary` initializes the mapped prefix. `descriptorInitRun` specializes full coverage. `descriptorBlocked` checks the next replay step on partial coverage. The ordinary layout reaches `descriptorPoint` via `Input.flowDescriptors`. The crossing layout stops at the first formatting call. |
| Frame metadata extrema | `M0/Memory/FrameMeta/Extrema/{Spec,Proof,Link,Seed,Setup,Full,Count,Layout}.lean`, `Extrema.counted`, `Extrema.valid`, `Geometry.Scan.execute` | From `frameMeta + 0x3a` to `+0xd8` for a table of at most 512 records with a tracked entry and ordered suffix. Handles a masked prefix and an empty suffix. Empty, oversized and fully masked inputs reach their error entries. The linked boot producer emits six records. |
| Normalizer append | `M0/Runtime/Geometry/Emit/{Spec,Proof,Link}.lean`, `Normalize.emitValid`, `Normalize.full` | From `normalizeRegions + 0x2d6` to `+0x1a4` or `+0x306`, for any slot below 512 with the search registers prepared. The full-table guard reaches `+0x3b4` without writing. |
| Normalizer search and compaction | `M0/Runtime/Geometry/Search/{Spec,Proof,Link,Complete,Overflow}.lean`, `Compact/{Spec,Proof,Link,Partition}.lean` | After the stack copy at `+0x16a` through the final memcpy call. `Search.valid` accepts 1 to 512 unsorted, overlapping inputs with representable ends. Bound distinct positive cuts through the chosen endpoint before compaction. Use `result_correct` for aligned partitions, `overflowValid` for a full output and `Compact.valid` for in-place merges and moves. Boot still supplies three inputs. |
| Early pool selection | `M0/Runtime/Geometry/Selection/{Spec,Compare,Proof,Link,Setup,Release,Published,Safety}.lean`, `Selection.valid`, `Selection.tableValid` | The loop at `allocatorInit + 0xae` to `+0x12a` takes any nonempty readable list of positive nonwrapping rows. The body from the successful lock result to return takes 1 to 512 rows. Preserve ties, the split at 4 GiB, the sentinel for a missing pool and the logging guard. Derive boot schedules via `Selection.specialize`. |
| Early allocation sequences | `M0/Runtime/Pools/Arena.lean`, `M0/Runtime/Geometry/Selection/{Cursors,Fields,Calls}.lean`, `Backed.initialize`, `Allocation.Batch.verify` | Pass the returned memory into `early_alloc` with a supplied spill slot and return PC. The AP specialization requires a low pool. Requests are positive page multiples below `2^63`. Both success paths, failure and later retries are covered. The intervening caller is outside the contract. |
| Region production through allocator return | `M0/Runtime/Geometry/Pipeline/{Spec,Proof,Complete,Link,Certified}.lean`, `Input.fullValid`, `FullTrace.requests`, `BootFile.allocator` | Start at aligned records for arbitrary tables. The file specialization derives the three records and checked allocator fields from `KA.nodeFind`. Keep the input and pre-compaction limits distinct. |
| AP copy and publication | `M0/Runtime/Allocation/Spill/{Spec,Proof,Link,Selection,Failure,Exhaustion,Adjacent,Report}.lean`, `M0/Safety/Spill.lean` | `LogSafety.apReady` provides the shared report through the first formatting call. `LogSafety.adaptive` includes a low pointer table with copies crossing 4 GiB into the adjacent high pool. Track both cursor snapshots. Use `stoppedValid` at failure. The low-only path has an exact schedule, unchanged high cursor and one-hart bypass. |
| Early boot to the metadata log | `M0/Runtime/EarlyBootPost.lean`, `Format/RecordAt.lean`, `Input.earlyBootPost` | Carry the report, stack arguments, memory bounds and first-borrow fields once. Use `Origin.post` for later proofs. Keep the exact prefix for callers. Derive any extra parser-dependent facts before this boundary. The high AP fallback still stops at the call. |
| Serial unlock to descriptor allocation | `M0/Runtime/Format/DescriptorResume.lean`, `Console.unlockDescriptors` | Use `DescriptorReady` for the current frame, per-CPU pointer, guard counter and first-borrow fields. Keep the DTB and prefix in the caller. |
| `boot_pt::with_borrow` and recursive walk | `M0/Runtime/Metadata/Borrow/{Traversal,Unwind,Writeback,Publish}`, `Input.enterBorrow` | `Writeback.valid` traverses all 512 entries of each bootstrap table and marks level-3 slot 510 and root slot 511. `Publish.valid` writes the tag and root. Keep the seven empty ranges separate from the active mapping and retain the held lock. |
| Descriptor mapping and release | `M0/Runtime/Metadata/Borrow/{Mapping,Leave}`, `Verification/M0/Output.lean` | `Mapping.exactBudget` distinguishes success from page allocation and mapping stops. `mappedDescriptors` needs descriptor coverage and enough accessible table pages. |
| Kernel page-table initialization | `M0/Runtime/Kspace/{Spec,Proof,Link,Result}.lean` | `Kspace.valid` starts at `Take.returnPC`. It logs the static message and dispatches a one-page allocation. Carry both borrow flags and all accessed list counts from `Origin.cache`. Use `Post.published` to retain the descriptor and global list invariants. |
| Local pool miss | `M0/Runtime/Kspace/Pool/{Spec,Proof,Link}.lean`, `Pool/Miss/{Frame,Search,Return}` | From `KA.poolAlloc` to `Pool.exitPC`. The 32 KiB refill uses order 3. Search orders 3 through 17, restore the callee's registers and branch on the empty result. Use `Pool.Post` for the live registers, spill slots, borrow flags and local counters. |
| Initial free lists | `M0/Runtime/FrameAllocator/Drain/{Spec,Prepare,Proof,Trace,Link,Result}.lean` | `Drain.valid` traverses all scheduled jobs. `Drain.Result` proves descriptor roles, unique coverage, the two byte totals, lock release and the register return. Keep the initial cleared pool distinct from later unlocked pools. |
| `PteTrait::from_repr` pointer branch | `M0/Runtime/Metadata/Borrow/{Update,Encode}`, `Traversal.beforeStore` | `Update` prepares the parent stack. `Encode.valid` covers tag 1 and the emitted address check from `0xffffffff80260cf0` through the return to `0xffffffff802563b0`. Other tags and the address assertion handler remain open. |
| `memcpy` | `M0/Memory/Copy/{Spec,Proof,Link}.lean`, `memcpy_at` | Aligned whole-doubleword copies. |

## Function migration queue

Work from the first reachable call or uncovered branch. Move a row to the existing contracts table once the ELF checks and at least one call-site composition pass. Record the exact entry and exit for any partial proof.

| Function or loop | Existing source or starting point | Scope to verify |
| --- | --- | --- |
| `pools::alloc` global fallback and the cache refill | `M0/Runtime/Kspace/Pool/{Spec,Proof,Link}.lean` | Continue at `Pool.exitPC` (`rv_pc% KA.poolAlloc [145]`, before the sstatus read). Both CPU-local borrows are held. Preserve the translation token, account for global allocation failure and prove release of the borrows on return to the constructor. |
| `Formatter::pad_integral`, `LowerHex::fmt` | `M0/Runtime/PadIntegral`, `M0/Runtime/Format/Range.lean` | Extend signs, width and prefixes when another reachable caller needs them. |
| `Formatter::pad`, `core::fmt::write` | `M0/Runtime/Format/{Pad,Fields,Inner}.lean` | Abstract the writer callback, slice and saved registers. Reuse at nested calls. |
| Frame metadata error handling | `M0/Memory/FrameMeta/Extrema/{Seed,Count}.lean` | Continue from the error entries if a caller can reach them. A branch to an error entry establishes no property about the handler body. |
| Memory region producer | `M0/Runtime/Geometry/{Parser,Align,Pipeline}` | Extend raw DTB collection and the alignment scan to additional banks or reservations. Supply the new rows to `Pipeline.Input.fullValid`. Reuse the proved normalizer and allocator. |
| Early allocation callers | `M0/Runtime/Allocation/Spill` | Handle absent low pools and the pointer table in high memory when reachable. Extend the high-copy branch past the first formatting call, and cover nonadjacent pools and reachable failure handlers. |
| `memcpy` remaining paths | `M0/Memory/Copy` | Extend short, unaligned and trailing-byte paths when encountered. |
| `memset` and lock operations | Identify actual ELF symbols or inlined loops at their callers | Prove arbitrary byte fills and lock invariants with the appropriate concurrency model. |

Check the current proof before acting on any queue entry. A routine may have been inlined, replaced or removed after relinking.
