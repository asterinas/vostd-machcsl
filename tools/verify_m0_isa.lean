import M0.Runtime.Reloc.Family.ProposeLoop
import M0.Runtime.Reloc.Family.Statuses
import MachCSL.Binary.Embed

namespace M0.StatusChecks
open MachCSL M0.Runtime M0.Runtime.Reloc

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)
elab "loop_dtb%" : term => do
  let path := (← IO.getEnv "M0_ARGS_DTB").getD ".lake/m0/virt-2-64.dtb"
  MachCSL.Binary.embed path

def src : File := loop_dtb%

elab "status_loop%" : term => Feature.proposeLoop image src

def plan : Feature.Plan := status_loop%

private theorem step {c : Cut} {r : Feature.Round} {rs : List Feature.Round}
    (h : r.valid image src c) (t : Feature.loop image src r.out rs) :
    Feature.loop image src c (r::rs) := ⟨h,t⟩

local macro "check_parts" : tactic =>
  `(tactic| (
    repeat' refine Family.push (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

theorem check : plan.valid image src := by
  constructor
  · check_parts
  repeat' refine step (by
    refine ⟨by decide +kernel,?_,?_,?_⟩
    all_goals check_parts) ?_
  rw [Feature.loop]
  decide +kernel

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
  let extra := deps.filter fun n => !permitted.contains n
  unless extra.isEmpty do throwError "extra ISA proof axioms {extra}"
  Lean.logInfo m!"ISA loop checked for every nonempty subset of {plan.rounds.length} CPU slots"

end M0.StatusChecks
