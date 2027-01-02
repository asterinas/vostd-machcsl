import Verification.M0.Regression.ISAReuse
import Verification.M0.Regression.Bytes
import M0.Certificates.Family.Traversal.Fields.Spec

/-! Keep the same two CPU records, but change the extension set of
only the second one. Its cached proof must be rejected and the two
different strings need independent calls. -/
namespace M0.VirtualQueries.ISAString
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "changed_second_isa%" : term => do
  let some h := (Traversal.Fields.isa dt2)[1]? | throwError "Missing second ISA property"
  unless h.size > 8 && dt2.byte (h.start + 8) == 100 do
    throwError "Expected the single-letter D extension"
  return M0.Regression.fileExpr (Edit.put dt2 (h.start + 8) 120)

def changed : File := changed_second_isa%

theorem rejected : pair.measure image changed (proposalBudget changed.size)
    (extensions.target changed) = none := by kernel_rfl

check_isa_properties changed as distinct, distinctValid

theorem fresh :
    distinct.book = [] ∧ distinct.direct = 2 ∧ distinct.cached = 0 ∧ distinct.masks ≠ pair.masks :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩

run_cmd M0.Regression.audit [``rejected,``distinctValid,``fresh]

end M0.VirtualQueries.ISAString
