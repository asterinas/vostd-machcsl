import Verification.M0.Regression.StatusSource
import Verification.M0.Output

/-! Change RAM, timebase and hart IDs while disabling the editable
fourth slot. The target reuses the source proof for the absent, long
and short CPU statuses. The short spelling has a second branch too. -/
namespace M0.StatusChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def edits (dt : File) : Option File := do
  let off ← withStatus dt 3 false
  let moved ← withId off 2 13
  let clock ← withTimebase moved 12000000
  return withBank clock ⟨0x80000000,2^33⟩

elab "status_target%" : term => do
  let some dt := edits source | throwError "bad mixed status fixture"
  return M0.Regression.fileExpr dt

def target : File := status_target%

example : edits source = some target := by kernel_rfl
example : Runtime.discover target = some ⟨⟨0x80000000,2^33⟩,[1,13]⟩ := by kernel_rfl

verify_input target using_restricted source, sourceProfile as selected

example : selectedPlan.map (fun p => (p.supervisor.isSome,p.reset.isSome)) = some (true,true) := by
  kernel_rfl

def permitted (tree : File) := Family.Mixed.accepts image source tree
  sourceProfileCertificate.route.children sourceProfileISA

-- The broad scan mask permits a write to the fixed disabled string.
-- The mixed ISA profile rejects it, as well as a modified ISA string.
example : agrees (scanMask source) source (Edit.put target 696 120) = true := by kernel_rfl
example : permitted (Edit.put target 696 120) = false := by kernel_rfl
example : permitted (Edit.put target 1264 104) = false := by kernel_rfl
example : withStatus source 2 false = none := by kernel_rfl

def shortOff := (withStatus target 1 false).get (by decide +kernel)

example : Runtime.discover shortOff = some ⟨⟨0x80000000,2^33⟩,[13]⟩ := by kernel_rfl

-- Reuse an imported four-slot scan on a one-slot input. Its ISA now
-- starts at byte 768. Both the exact mask and the block count agree
-- with the independent canonical proof for this input.
def single : File := M0.ConfigChecks.dt1
check_selected_loop single as singleISA, singleValid

example : singleISA.book[0]? = sourceProfileISA.book[1]? := by kernel_rfl

theorem singleRun : Feature.Verified image single
    ((Feature.Canonical.layout single).blocks single single) := by
  have run := Feature.Mixed.Selected.evidence singleValid (Agreement.refl _ _)
  rw [show singleISA.masks = .reference by kernel_rfl,
    show singleISA.blocks = (Feature.Canonical.layout single).blocks single single by kernel_rfl] at run
  exact run

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
  [MachGS hlc GF] [CurCtx]

theorem log : LogSafety (GF := GF) target := selectedFile.log

theorem reuse {tree : File} (ok : permitted tree = true) : LogSafety (GF := GF) tree :=
  (BootFile.of_mixed sourceProfile ok).log

theorem shortLog : LogSafety (GF := GF) shortOff := reuse (by kernel_rfl)

run_cmd do
  let some body := (← getConstInfo ``singleValid).value? (allowOpaque := true)
    | throwError "Missing single-CPU proof body"
  unless body.getUsedConstants.contains ``sourceProfileValid do
    throwError "The relocated scan did not use the imported proof"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``sourceProfile, ``sourceFile, ``selectedFile, ``selected, ``log, ``reuse,
      ``shortLog, ``singleValid, ``singleRun] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.StatusChecks
