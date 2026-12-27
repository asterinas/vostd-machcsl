import M0.Runtime.Reloc.Family.CheckLoop
import M0.Runtime.Reloc.Family.Statuses
import Verification.M0.Image
import Verification.M0.DeviceTree

namespace M0.IsaChecks
open MachCSL M0.Runtime M0.Runtime.Reloc

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

open M0.Artifact (image)
def src : File := required_tree%

elab "status_offsets%" : term => return Lean.toExpr (Feature.Canonical.offsets src)

elab "status_loop%" : term => do
  if Feature.Canonical.compatible image src then
    Lean.logInfo m!"deriving ISA proof from the DTB without branch snapshots"
    return Lean.mkApp (Lean.mkConst ``Feature.Canonical.layout) (Lean.mkConst ``src)
  if (← IO.getEnv "M0_REQUIRE_SHARED") == some "1" then
    throwError "file does not match the shared ISA loop"
  Feature.proposeLoop image src

def plan : Feature.Plan := status_loop%

-- Only the proof matching this file's elaborated plan is used.
set_option linter.unreachableTactic false in
theorem check : plan.valid image src := by
  unfold plan
  first
    | apply Feature.Canonical.sound
      rw [show Feature.Canonical.offsets src = status_offsets% from by kernel_rfl]
      check_isa_slots
    | check_isa_plan

theorem slots : Feature.Slots src plan.rounds := by decide +kernel

theorem arbitrary (on : Nat → Bool) (active : ∃ r ∈ plan.rounds, on r.pos = true) :
    let dt := Feature.assign on src plan.rounds
    Feature.Verified image dt (plan.blocks src dt) :=
  Feature.Plan.forAllStatuses on check (Family.Agreement.refl _ _)
    (by unfold Family.Edit.packed; decide +kernel)
    (by unfold Family.Edit.packed; decide +kernel) slots active

run_cmd do
  let deps ← Lean.collectAxioms ``arbitrary
  let permitted ← Lean.collectAxioms ``Feature.Plan.forAllStatuses
  let extra := deps.filter fun n => n == ``sorryAx || !permitted.contains n
  unless extra.isEmpty do throwError "extra ISA proof axioms {extra}"
  Lean.logInfo m!"ISA loop checked for every nonempty subset of {plan.rounds.length} CPU slots"

end M0.IsaChecks
