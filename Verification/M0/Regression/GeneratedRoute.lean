import Verification.M0.Library
import Verification.M0.Regression.ChildTarget

/-! No route is supplied. Instantiate one checked profile with nine
new short CPU records, changed names and table locations. -/
namespace M0.GeneratedRoute
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "many_tree%" : term =>
  return fileExpr (Binary.File.pack (Independent.encode 1 true none [9,1,8,3,5,4,6,7,2] true 144
    ⟨"devid0","spi","thermal-control@2384"⟩))

def tree : File := many_tree%

private def profile : Traversal.Library := traversal_library%

def traversal := (profile.derive image tree 10).get (by kernel_rfl)

example : Runtime.discover tree = some ⟨⟨0x80000000,0x08000000⟩,[9,1,8,3,5,4,6,7,2,0]⟩ :=
  by kernel_rfl
example : traversal.route.children.items.length = 12 := by kernel_rfl
example : (profile.derive image tree 9).isSome = false := by kernel_rfl
example : (profile.derive image IndependentSource.tree 1).isSome = true := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Family.advance
  for name in [``Traversal.Profile.derive,``traversal] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "Additional axioms in {name}: {extra}"

end M0.GeneratedRoute
