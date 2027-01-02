import Verification.M0.Regression.Audit
import Verification.M0.Regression.SkipComparison
import Verification.M0.Search.Retry

/-! Rotate a complete existing /chosen record to the first child slot.
Insert two NOPs before the root BEGIN_NODE. No sibling comparison proof is
available to the two argument calls. The same matching paths must work
after the unseen later subtrees and the root properties change. -/
namespace M0.TreeFirst
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word zeroField)
open private M0.SkipComparison.insert from Verification.M0.Regression.SkipComparison
open M0.FileChecks (embedded argumentRun)
local instance treeFirstWindow : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

elab "chosen_first% " src:ident : term => do
  let sample ← embedded src
  let some doc := Fdt.Format.decode sample | throwError "Missing tree"
  let result := Fdt.Format.Library.report doc "chosen"
  let .found j := result.outcome | throwError "No chosen"
  let some first := result.calls.head? | throwError "Chosen already first"
  let some (stop,_) := Fdt.Format.shapeAt doc j | throwError "No closed chosen"
  let bytes := rawBytes sample
  let moved := Binary.File.pack (bytes.extract 0 first.pos ++ bytes.extract j (stop+4) ++
    bytes.extract first.pos j ++ bytes.extract (stop+4) bytes.size)
  return fileExpr (M0.SkipComparison.insert moved doc.hdr.start (word 4 ++ word 4))

def rearranged : File := chosen_first% M0.SkipComparison.sample
elab "reverse_siblings%" : term => do
  let some doc := Fdt.Format.decode rearranged | throwError "Missing tree"
  let visits := (Fdt.Format.Library.report doc "reserved-memory").calls
  let some a := visits[1]? | throwError "Missing first sibling"
  let some b := visits[2]? | throwError "Missing second sibling"
  let bytes := rawBytes rearranged
  return fileExpr (Binary.File.pack (bytes.extract 0 a.pos ++ bytes.extract b.pos (b.stop+4) ++
    bytes.extract a.pos b.pos ++ bytes.extract (b.stop+4) bytes.size))

def target : File := reverse_siblings%

derive_chosen rearranged as direct

theorem noSkips : direct.args.paths = [] ∧ direct.initrd.paths = [] := ⟨rfl,rfl⟩

theorem startsAtChosen : (Fdt.Format.decode target).map
    (fun doc => Fdt.Format.Library.report doc "chosen") = some ⟨.found 124,[]⟩ := by kernel_rfl

theorem returns : ∃ n, argumentRun target n :=
  direct.trace (by kernel_rfl) (by kernel_rfl)

/-- Both matched suffixes came from a root with no properties.
Add two NOPs after its name and two distinct property records,
without regenerating an instruction path. -/
elab "extra_fields% " gap:ident : term => do
  let some doc := Fdt.Format.decode target | throwError "Missing tree"
  let atBody := Fdt.Format.Library.bodyAt doc.hdr doc.tokens
  let a := zeroField 20 0
  let b := zeroField 4 53
  let pads := if gap.getId == `between then word 4 ++ a ++ word 4 else word 4 ++ word 4 ++ a
  return fileExpr (M0.SkipComparison.insert target atBody (pads ++ b))

def extended : File := extra_fields% leading
def interrupted : File := extra_fields% between

theorem relocated : ∃ n, argumentRun extended n :=
  direct.trace (by kernel_rfl) (by kernel_rfl)

/-- Move the root and the two fields together by four more NOPs. The
first observation now ends at the second cursor load, so the same
leading-NOP proof applies to both entries. -/
elab "more_root_nops%" : term => do
  let two := word 4 ++ word 4
  return fileExpr (M0.SkipComparison.insert extended (Fdt.word extended 8) (two ++ two))

def shifted : File := more_root_nops%
def shorter : Success.MatchPath := retry_match% rearranged
def rescan : M0.FileChecks.Structural.Search :=
  ⟨direct.args,direct.initrd,shorter,by kernel_rfl⟩

theorem rescanned : direct.accepts shifted = false ∧ ∃ n, argumentRun shifted n :=
  ⟨by kernel_rfl,rescan.retryTrace (by kernel_rfl) (by kernel_rfl)⟩

theorem stopsAtGap : (Fdt.Format.decode interrupted).isSome = true ∧
    rescan.retryAccepts interrupted = false := by constructor <;> kernel_rfl

run_cmd M0.Regression.audit [``direct,``startsAtChosen,``returns,``relocated,``rescanned,``stopsAtGap,
      ``RootFields.BeforeRoot.linked,``RootFields.BeforeRoot.openRoot,
      ``RootFields.BeforeRoot.Retry.trace,``RootFields.trace,``Fdt.Format.Library.rootSearch_trace]

end M0.TreeFirst
