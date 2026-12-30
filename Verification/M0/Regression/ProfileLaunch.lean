import Verification.M0.TraversalProfile
import Verification.M0.Regression.AugmentedRoute

/-! An end-to-end launch proof using a traversal generated solely
from the earlier instruction proofs and the new target file. -/
namespace M0.ProfileLaunch
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.AugmentedRoute (library tree)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

verify_input tree using_traversal library as boot

example : bootPlan.map (·.resources) = Runtime.discover tree := by kernel_rfl
example : bootPlan.map (·.resources.ids) = some [0] := by kernel_rfl
example : bootPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := (← Lean.collectAxioms ``boot).filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Additional axioms {extra}"

end M0.ProfileLaunch
