import Verification.M0.Automatic
import Verification.M0.Regression.StatusSource

/-! A long failure reason changes while a short status turns off. The
source also has a CPU with no status. Its selected path and its editable
script both miss, but the source traversal remains valid. -/
namespace M0.ReprobeChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.StatusChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def changed (dt : File) : Option File := do
  let off ← withStatus dt 1 false
  let moved ← withId off 3 17
  let failure := Edit.write moved (696 + 12) 11 0x756e737570706f72746564
  return withBank failure ⟨0x80000000,2^32⟩

elab "reprobe_target%" : term => do
  let some dt := changed source | throwError "bad status edit"
  return M0.Regression.fileExpr dt

def target : File := reprobe_target%

example : changed source = some target := by kernel_rfl
example : Fdt.cstr target 696 24 = some (Fdt.ascii "fail-device-unsupported") := by kernel_rfl
example : Observed.accepts source target = false := by kernel_rfl
example : Family.Mixed.accepts image source target sourceProfileCertificate.route.children
    sourceProfileISA = false := by kernel_rfl
example : Observed.sameLayout source target = true := by kernel_rfl
-- Changing the ISA text or the length of the status invalidates the traversal.
example : Observed.sameLayout source (Edit.put target 1264 104) = false := by kernel_rfl
example : Observed.sameLayout source (Edit.write target 688 4 23) = false := by kernel_rfl

verify_input target as refreshed

example : refreshedPlan.map (·.resources) = some ⟨⟨0x80000000,2^32⟩,[2,17]⟩ := by kernel_rfl
example : refreshedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl
example : refreshedFileISA.visits.length = 2 := by kernel_rfl

run_cmd do
  let some body := (← getConstInfo ``refreshedFile).value? (allowOpaque := true)
    | throwError "Missing target proof"
  unless body.getUsedConstants.contains ``refreshedObserved && body.getUsedConstants.contains ``refreshedFileValid do
    throwError "Expected the source traversal with the target ISA proof"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := (← Lean.collectAxioms ``refreshed).filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Extra proof dependencies {extra}"

end M0.ReprobeChecks
