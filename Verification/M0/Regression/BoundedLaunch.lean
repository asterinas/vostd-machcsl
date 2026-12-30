import Verification.M0.Automatic
import Verification.M0.Regression.Reordered

/-! Verify the entire launch with reordered siblings and three CPU
visits. The proof finds the imported code and checks both shared ISA scans, the
selected masks and every block of each independent query. -/
namespace M0.BoundedLaunch
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Reordered (tree)
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

verify_input tree as launch

example : launchPlan.map (·.resources) = some ⟨⟨0x80000000,0x08000000⟩,[4,3,0]⟩ :=
  by kernel_rfl
example : launchPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true :=
  by kernel_rfl
example : launchISA.visits.length = 3 := by kernel_rfl
example : launchISA.book.length = 2 := by kernel_rfl
example : launchISA.visits.all (fun v => v.before.all (fun x => x.1 ≤ BoundedISA.cutLimit)) = true :=
  by kernel_rfl
example : launchISA.tail.all (fun x => x.1 ≤ BoundedISA.cutLimit) = true := by kernel_rfl
example : launchArgumentsCuts.all (fun x => x.1 ≤ BoundedISA.cutLimit) = true := by kernel_rfl
example : launchISA.masks.low = 0x000027e5c80011ad ∧ launchISA.masks.high = 0x20250090 := by
  decide +kernel

run_cmd do
  let some body := (← getConstInfo ``launchTraversal).value? (allowOpaque := true)
    | throwError "Missing target traversal"
  unless body.getUsedConstants.contains ``M0.Reordered.traversal do
    throwError "Expected the earlier completed traversal"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := (← Lean.collectAxioms ``launch).filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Additional axioms {extra}"

end M0.BoundedLaunch
