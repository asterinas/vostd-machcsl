import Verification.M0.Traversal
import Verification.M0.Regression.Independent

/-! With memory after the processor tree, locating the RAM tuple scans
each CPU. Sibling names and hart IDs differ. One proof covers their
repeated skip_node body, including the caller's live stack suffix. -/
namespace M0.SiblingSearch
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "sibling_tree%" : term =>
  return fileExpr (MachCSL.Binary.File.pack (Independent.encode 1 true none [1,2,3]))

def tree : File := sibling_tree%

check_memory tree as count, memoryProof

example : memoryProofCutsGroup.2.length = 1 := by kernel_rfl
example : Runtime.discover tree = some ⟨⟨0x80000000,0x08000000⟩,[1,2,3,0]⟩ := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Family.advance
  for name in [``Pattern.SkipShape.applyAt_ok,``Pattern.SkipShape.find_ok,``memoryProof] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "Additional axioms in {name}: {extra}"

end M0.SiblingSearch
