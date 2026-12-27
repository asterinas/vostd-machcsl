import M0.Runtime.Reloc.Family.CheckLoop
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

theorem check : plan.valid image src := by check_isa_plan

theorem slots : Feature.Slots src plan.rounds := by decide +kernel

theorem arbitrary (on : Nat → Bool) (active : ∃ r ∈ plan.rounds, on r.pos = true) :
    let dt := Feature.assign on src plan.rounds
    Feature.Verified image dt (plan.blocks src dt) :=
  Feature.Plan.forAllStatuses on check (Family.Agreement.refl _ _)
    (by unfold Family.Edit.packed; decide +kernel)
    (by unfold Family.Edit.packed; decide +kernel) slots active

/-- Regression only. An unsupported layout can still pass the ordinary
proof via the original evaluator. A strict run detects that fallback. -/
private def shared (img : Image) (dt : File) (p : Feature.Plan) : Bool := Id.run do
  let guard := Family.scanMask dt
  let matchesCut (xs : Feature.Pieces) (v : Option (Nat × Cut)) : Bool :=
    match xs,v with
    | [(n,t)],some (m,u) => n == m && Pattern.ISA.same t u
    | _,_ => false
  let lead := Pattern.ISA.Lead.applyAt img dt guard Feature.start
  unless matchesCut p.before (lead.map (Pattern.ISA.Lead.count,·)) do return false
  let mut c := p.entry
  for r in p.rounds do
    let mask := Feature.branchMask dt r.pos
    unless matchesCut r.skip (Pattern.ISA.tryArm .disabled img (Feature.paint dt r.pos false) mask c)
      do return false
    unless matchesCut r.probe (Pattern.ISA.tryArm .inspect img (Feature.paint dt r.pos true) mask c)
      do return false
    unless matchesCut r.back (Pattern.ISA.tryArm .resume img dt guard r.resume) do return false
    c := r.out
  return true

run_cmd do
  if (← IO.getEnv "M0_REQUIRE_SHARED") == some "1" then
    unless shared image src plan do throwError "an ISA segment used the generic evaluator"
    Lean.logInfo m!"shared ISA prefix and all three paths for {plan.rounds.length} CPU slots"
  let deps ← Lean.collectAxioms ``arbitrary
  let permitted ← Lean.collectAxioms ``Feature.Plan.forAllStatuses
  let extra := deps.filter fun n => !permitted.contains n
  unless extra.isEmpty do throwError "extra ISA proof axioms {extra}"
  Lean.logInfo m!"ISA loop checked for every nonempty subset of {plan.rounds.length} CPU slots"

end M0.StatusChecks
