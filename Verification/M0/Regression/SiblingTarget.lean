import Verification.M0.Regression.Sibling

/-! The earlier proof saw three short CPU nodes. Here only one remains,
the peripheral tree is deeper and the structure block has moved. -/
namespace M0.SiblingTarget
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "sibling_target%" : term =>
  return fileExpr (MachCSL.Binary.File.pack (Independent.encode 3 true none [4] false 96))

def tree : File := sibling_target%

check_memory tree as count, memoryProof

example : Runtime.discover tree = some ⟨⟨0x80000000,0x08000000⟩,[4,0]⟩ := by kernel_rfl

run_cmd do
  let some body := (← getConstInfo ``memoryProofCutsCode).value? (allowOpaque := true)
    | throwError "Missing skip_node proof"
  unless body.getUsedConstants.contains ``M0.SiblingSearch.memoryProofCutsCodeStep0 do
    throwError "A lone relocated CPU should reuse the source proof"

end M0.SiblingTarget
