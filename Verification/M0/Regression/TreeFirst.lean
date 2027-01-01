import Verification.M0.Regression.SkipComparison

/-! Rotate a complete existing /chosen record to the first child slot.
No comparison proof is available to the two argument calls. The same
matching paths must work after the unseen later subtrees change. -/
namespace M0.TreeFirst
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr)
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
  return fileExpr (Binary.File.pack (bytes.extract 0 first.pos ++ bytes.extract j (stop+4) ++
    bytes.extract first.pos j ++ bytes.extract (stop+4) bytes.size))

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
    (fun doc => Fdt.Format.Library.report doc "chosen") = some ⟨.found 116,[]⟩ := by kernel_rfl

theorem returns : ∃ n, argumentRun target n :=
  direct.trace (by kernel_rfl) (by kernel_rfl)

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``direct,``startsAtChosen,``returns,``Success.MatchPath.trace,
      ``Fdt.Format.Library.success_trace] do
    unless ← FileChecks.Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.TreeFirst
