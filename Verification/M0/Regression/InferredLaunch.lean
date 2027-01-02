import Verification.M0.Regression.Audit
import Verification.M0.Regression.InferredSearch

/-! Reuse both independent /chosen results, check the new reservation
search from the linked instructions and validate both launch plans. -/
namespace M0.InferredSearch
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

-- No source, schedule, skip list or optional source scope here.
verify_input target as launch

example : launchPlan.map (·.resources) = some ⟨⟨0x80000000,0x08000000⟩,[0]⟩ := by kernel_rfl
example : launchPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl

run_cmd do
  for (result,used) in [(``launchArguments,``indexedArgumentsSaved),
      (``launchInitrd,``indexedInitrdSaved),(``launchReservationsExists,``Structural.Tables.trace)] do
    let some body := (← getConstInfo result).value? (allowOpaque := true)
      | throwError "Missing generated query {result}"
    unless body.getUsedConstants.contains used do throwError "{result} missed {used}"
  M0.Regression.audit [``launch]

end M0.InferredSearch
