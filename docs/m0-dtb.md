# What a checked DTB establishes

The predicates below answer different questions about the same byte array.
They live in `M0.Runtime.Fdt.Format` unless indicated otherwise.

| Question | Lean entry point | Scope |
| --- | --- | --- |
| Is this a well-formed v17 structure under the selected rules? | [`check`, `decode`, `Valid`](../M0/DeviceTree/Format/Check.lean) | File layout, reservations, tokens and names |
| Which tokens contain nonzero alignment bytes? | [`fillIssues`](../M0/DeviceTree/Format/Fill.lean) | Original token offsets in a document accepted with opaque fill |
| Can M0 extract its resources? | [`bootResources`](../M0/DeviceTree/Format/Check.lean) | Projects the checked tokens into the existing resource parser |
| What happens on a direct root lookup in `fdt` 0.1.5? | [`Library.query`](../M0/DeviceTree/Format/Find.lean) | One nonempty component such as `"chosen"`, before alias fallback |
| Do resource queries agree with M0? | [`Library.views_agree`](../M0/DeviceTree/Format/Cpus.lean) | Successful direct node and field iterators, with a successful projection |
| Can the linked ELF skip a particular subtree? | [`nodeAt`](../M0/DeviceTree/Format/Subtree.lean), [`Valid.skip_query`](../M0/DeviceTree/Format/Link.lean) | A reached call with the required register, memory and stack conditions |
| Where can a root NOP stop the argument reader? | [`Library.endpoint`](../M0/DeviceTree/Format/Endpoint.lean), [`Library.stopped`](../M0/DeviceTree/Format/Stopped.lean) | A direct search with at least one completed skip and supported comparisons |
| Can the linked argument parser return? | [`Library.rootSearch_trace`](../M0/DeviceTree/Format/RootSearch.lean) | One structure report, both searches and the matching code paths |
| Can the kernel use this input? | M0's boot contracts and `BootFile` | Multiple calls, resource constraints and machine execution |

These checks can disagree. For example, `check dt` can accept a
tree with a NOP between siblings while a particular lookup in `fdt` stops
early. The QEMU sample passes M0 resource decoding and fails strict fill checks. A
successful source-level lookup still needs evidence that the linked
caller reaches the function with sufficient stack, accessible bytes
and the right saved state. Each theorem below identifies the evidence
it consumes.

## The structural profile

`check_iff` proves that the executable check succeeds exactly when there
is a `Valid` document. This equivalence is internal to the following profile.
The [DTSpec v0.4 header](https://github.com/devicetree-org/devicetree-specification/blob/v0.4/source/chapter5-flattened-format.rst#L90-L136)
supplies the version and block fields.

* The file length equals `totalsize`. The version pair is 17 and 16. The
  header, [reservation map](../M0/DeviceTree/Format/Envelope.lean), structure
  and strings occur in that order with optional gaps. Map entries are
  8-byte aligned and terminate in a pair of zeroes. Nonempty reservations
  fit in 64-bit address space and do not overlap. `placed` additionally
  checks alignment of the physical address.
* The [reader](../M0/DeviceTree/Format/Lexical.lean) bounds names, values
  and their padding by the structure block. A property key must terminate
  in the strings block. A nonempty strings block ends in NUL. The unique
  `FDT_END` occupies the final four bytes of the structure block.
* The [grammar](../M0/DeviceTree/Format/Grammar.lean) accepts one empty-named
  root, arbitrary finite nesting and any sibling order. Properties precede
  children. Within each parent, property names and full child names are
  each unique. A child without a unit address cannot share a property name.
  The [name checks](../M0/DeviceTree/Format/Names.lean) use the DTSpec
  [node](https://github.com/devicetree-org/devicetree-specification/blob/v0.4/source/chapter2-devicetree-basics.rst#L115-L151)
  and [property](https://github.com/devicetree-org/devicetree-specification/blob/v0.4/source/chapter2-devicetree-basics.rst#L315-L337)
  alphabets. A non-root stem has 1–31 ASCII characters, begins with a
  letter and may contain letters, digits and `,._+-`. One optional `@`
  introduces a nonempty unit address from the same alphabet, with a
  digit allowed first and no separate length limit here. Property names
  have 1–31 characters, allow `?` and `#` as well and have no first-letter
  requirement.
* [DTSpec §5.4.1](https://github.com/devicetree-org/devicetree-specification/blob/v0.4/source/chapter5-flattened-format.rst#L285-L298)
  requires parsers to ignore every `FDT_NOP`. The checker follows the
  explicit node shape in [§5.4.2](https://github.com/devicetree-org/devicetree-specification/blob/v0.4/source/chapter5-flattened-format.rst#L300-L336).
  Any number may precede each opening, property and closing token, including
  between siblings. It conservatively requires `FDT_END` immediately after
  the root close. A NOP in that final gap is outside this profile. We leave
  its status under the general ignore rule open.
* Zeroed alignment bytes within a token are distinct from four-byte
  `FDT_NOP` tokens. The default `.zero` mode checks both alignment and
  zero fill as required by [DTSpec §5.4.1](https://github.com/devicetree-org/devicetree-specification/blob/v0.4/source/chapter5-flattened-format.rst#L241-L284).
  The boot search allows `.opaque`, which relaxes only the contents of
  these bytes. Both modes check the same extents.

`fillIssues dt` reports `none` if the relaxed profile fails, `some []` if
the strict profile succeeds and `some positions` with a nonempty list
when only the alignment fill prevents strict acceptance. The captured
two-hart QEMU input has [22 affected tokens](../Verification/M0/Regression/TreeLibrary.lean),
beginning at offset 96. An executable example in Lean is

```lean
import Verification.M0.Fixtures
import M0.DeviceTree.Format.Fill
open M0.Runtime.Fdt.Format
#eval fillIssues M0.ConfigChecks.dt2
#eval (check M0.ConfigChecks.dt2, check M0.ConfigChecks.dt2 .opaque)
```

This example returns `(false, true)` for the two checks. A separate
zero-filled sibling fixture retains the same NOP behavior. Neither
the original QEMU bytes nor the ELF are changed by the checker.

This profile leaves bus-specific `reg` and unit-address agreement, required
device bindings, boot CPU identity and firmware placement to other checks.
A tree with no devices can satisfy the grammar. [`Valid.parse` and
`bootResources_eq`](../M0/DeviceTree/Format/Check.lean) prove agreement
with the existing walk and resource decoder, including failure.
[`project_strip`](../M0/DeviceTree/Format/Padding.lean) erases NOP tokens
while preserving original file coordinates.

## Where the library and OSTD enter

The pinned [`fdt` constructor](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/lib.rs#L181-L192)
performs limited header checks. `Valid.constructor_checks` implies the
M0 constructor predicate. Traversal introduces further constraints.

* [`skip_current_node`](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/node.rs#L455-L473)
  scans contiguous properties and children before skipping NOPs and
  expecting a close. On a grammatical body, [`Library.skip_iff`](../M0/DeviceTree/Format/Skip.lean)
  characterizes exactly when this token loop returns the expected suffix.
  At every visited depth, each run of NOPs must end just before a close.
* [Direct lookup](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/node.rs#L331-L393)
  also skips NOPs before the root and at the start of its body. A later
  gap before another property or child can stop the search (`.stopped`).
  A gap inside a skipped sibling can hit its assertion (`.unexpected`).
  The first matching component returns immediately. With no `@` in the
  query, this implementation compares the stem only. A successful
  `"cpus"` lookup says nothing about skipping that subtree for `"chosen"`.
* The [property and child iterators](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/node.rs#L53-L124)
  differ. `properties()` skips NOPs before each property. `children()`
  accepts NOPs between direct children, but a gap within the parent's
  property list can end iteration before the first child. It skips each
  child subtree before yielding it. [`Inventory.result`](../M0/DeviceTree/Format/Children.lean)
  characterizes full consumption, distinguishing early termination from
  the nested assertion.
* [`Library.compatible`](../M0/DeviceTree/Format/Canonical.lean) compares
  the direct search with the same search on the token stream after
  ignoring NOPs. Every ordinary hit or exhausted search agrees. On the
  two gap examples the cleaned lookups find `/chosen` at original file
  offsets 1204 and 1844 respectively.
* The public [alias fallback](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/lib.rs#L279-L282)
  passes the full request to [`resolve_node`](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/standard_nodes.rs#L94-L106).
  For an absolute single-component request the leading slash cannot
  occur in a valid property name. [`Library.absolute_eq`](../M0/DeviceTree/Format/Aliases.lean)
  proves that a retry after a direct miss neither resolves such a name
  nor introduces a new skip assertion.
* These source models exclude relative aliases, arbitrary paths and
  `all_nodes()`. [`Fdt::chosen`](https://github.com/repnop/fdt/blob/0c2fb5b9ce1001e524c8241d3f26f80d76086598/src/lib.rs#L221-L224)
  uses the direct lookup. OSTD's
  [command-line fallback](https://github.com/asterinas/asterinas/blob/6764cd88768b6d57afb58385e2199c367bb7c1a4/ostd/src/arch/riscv/boot/mod.rs#L33-L35)
  handles a missing property only after `chosen()` has returned.
  [The audit](m0-audit.md#fdt-padding-and-library-behavior) records the
  independent host calls and linked failure branches.

The [resource views](../M0/DeviceTree/Format/Cpus.lean) combine the
root properties, the memory node, the CPU parent and its immediate
children. When both projections succeed, their data are equal, including
property offsets and child order. If a direct search has already skipped
the memory and CPU subtrees, [`resources_visited`](../M0/DeviceTree/Format/Retarget.lean)
recovers the resource result from those visits and successful discovery.

## Machine-code boundary

On a checked document, `nodeAt_iff` characterizes the selector at any
opening, including nested devices. It checks the skip order and
readability under the relocation mask. It computes the closing token's file offset and peak
additional child depth. Property payload bytes need no read permission
for this skip. [`Valid.scan_shape` and `Valid.probe_shape`](../M0/DeviceTree/Format/Shape.lean)
remove the mask checks after successful M0 resource decoding. All editable
ranges then lie within property values. The remaining test, `shapeAt`,
checks the NOP order and computes the extent. `Valid.decoded` proves the
same result for the existing ELF function decoder by induction.
`Valid.skip_query` requires a prefix reaching the call, the calling
convention, sufficient stack for that depth and the runtime assumptions.
It proves the mathematical walk boundary and the actual function return.

For a direct lookup, [`Library.observed`](../M0/DeviceTree/Format/Visits.lean)
proves that the completed calls in the report are consecutive skips with
the recorded extents. [`Library.chosen_run`](../M0/DeviceTree/Format/Run.lean)
links a selected prefix of those calls to the compiled program. It checks
the root entry and the stack cost of each selected subtree.

For a nonempty prefix, [`Library.ready`](../M0/DeviceTree/Format/Comparison.lean)
checks one reusable prologue against the caller's stack layout, ELF
query bytes, read-only constants and fixed loads. The only dynamic reads
allowed in this prologue are the four bytes of `FDT_BEGIN_NODE`.
[`Completed.comparison`](../M0/DeviceTree/Format/Comparison.lean) uses the
document and a successful resource lookup to recover the tag, exact name,
mask exclusions, byte bounds and negative comparison at each visit.
The per-visit check now consists of three inequalities. For file offset
`j`, structure end `limit` and recursive depth `depth`, they are

* `j ≤ 2^32 − 512`
* `limit − j − 8 ≤ 2^32 − 512`
* `80 × (depth + 1) + 192 ≤ caller.top`

The first two bounds come from the [symbolic offsets](../M0/Certificates/Family/Queries/FindNext/Ordinary/Parameters.lean).
The third protects the actual stack at this call. None of the three
is a syntax requirement of DTSpec. A selected prefix can stop before a
deeper subtree that exceeds the caller's available stack.

A [checked prologue](../M0/Certificates/Family/Queries/FindNext/Ordinary/Prefix.lean)
per call site reaches the first byte scan. The current ELF keys are bare
components of 1–15 bytes. Sibling names can have any nonzero ASCII length
within the checked slice. The [comparison](../M0/Certificates/Family/Queries/FindNext/Ordinary/Proof.lean)
reads and validates the actual name, advances the cursor, tests both the
full spelling and the stem before `@`, then restores the cursor on a miss.
Names longer than 15 bytes enter [`memchr_aligned`](../M0/Certificates/Family/Queries/FindNext/Ordinary/Memchr/Proof.lean).
The proof covers an unaligned prefix, any number of two-word probes,
the residual scan and the ELF constants used by this path.
[`mismatch_eq`](../M0/Certificates/Family/Queries/FindNext/Ordinary/Matching.lean)
relates the machine test to `Library.matchesName`. [TreeOrdinary](../Verification/M0/Regression/TreeOrdinary.lean)
uses a single prologue across both four-byte alignments and rejects a
proposed miss on `chosen@2` and `chosen@0123456789abcdef`.
The matching node itself still uses a separately checked caller path.

[`Library.endpoint`](../M0/DeviceTree/Format/Endpoint.lean) selects the last
completed skip and checks the entire prefix. If the result is `.stopped`,
[`Library.stopped`](../M0/DeviceTree/Format/Stopped.lean) proves the linked
missing-node branch under successful resource decoding and reusable caller
evidence. The proof recovers both ends of an arbitrary nonempty NOP run.
`Library.no_arguments` excludes every successful argument trace under
the current interpreter. An unsupported comparison or a lookup with no
completed skip falls outside this checker.

For the first `/chosen` lookup, [`BeforeRoot.openRoot`](../M0/Certificates/Family/Queries/FindNext/Opening/BeforeRoot/Link.lean)
uses a [fixed ELF check](../Verification/M0/Search/Root.lean) and the
[decoded root](../M0/DeviceTree/Format/RootProbe.lean) to handle any
number of NOPs before the root and its empty name. The default dispatcher
still includes the second root scan in its first matched path. The optional
[`Search.retryTrace`](../Verification/M0/Search/Retry.lean) uses
`retry_match%` to stop earlier and applies the NOP proof to both scans.
The matched paths still require their observed loads and the expected
`/chosen` offset modulo eight.

Both lookups share the [root property loop](../M0/DeviceTree/Format/RootFields.lean).
It skips leading NOPs after the root name and consumes any contiguous
property list. [TreeFirst](../Verification/M0/Regression/TreeFirst.lean)
checks both lookups after adding NOPs and properties before the first
child, `/chosen`. Adding four more NOPs before the root requires the shorter
path. Moving a NOP between properties blocks this search. Both proofs
check skipped siblings and yield a guarded `Family.Trace`.

- [Memory](../M0/Certificates/Family/Queries/FindNext/Memory/Link.lean)
  preserves the root property slice across skipped siblings. The returned
  iterator must agree with the decoded RAM offset and inherited cell widths.
  [TreeMemory](../Verification/M0/Regression/TreeMemory.lean) reuses the
  same proof after three long names move the memory node from offset 116
  to offset 228.
- [CPU counting](../M0/Certificates/Family/Queries/FindNext/Cpus/Link.lean)
  returns the parent and first-child cursors to the CPU iterator.
- [Reservations](../M0/DeviceTree/Format/Reservations.lean) covers an
  absent `/reserved-memory` followed by an unsuccessful alias lookup.
- [Initrd](../M0/Certificates/Family/Queries/FindNext/Initrd/Link.lean)
  checks a later independent `/chosen` call in its own stack frame.

[TreeFormat](../Verification/M0/Regression/TreeFormat.lean) covers small
positive and negative examples. [TreeLibrary](../Verification/M0/Regression/TreeLibrary.lean)
checks both QEMU cases, a separate zero-filled sibling case and both
strict relocated trees. [TreeEndpoint](../Verification/M0/Regression/TreeEndpoint.lean)
uses a single static frame check for the root gap, a shifted subtree
and a three-NOP gap. On `RelocatedSuffix.long`, the skip starting at
offset 268 returns after the close at 1020. The following NOP at 1024
still stops the later lookup. This distinction matters when composing
function proofs into a boot theorem.
