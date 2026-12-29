import Verification.M0.ObservedCache
import Verification.M0.Regression.DefaultCells
import Verification.M0.Regression.Single

/-! Reuse the selected probe of a tree without CPU status fields and the
observed trace of a tree without a CPU map. A status change must fall back
to the independently verified all-selections profile. -/
namespace M0.ObservedChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)
open M0.DefaultCellsChecks (tree independentFileCertificate)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

verify_observed_source tree using independentFileCertificate as selected
verify_observed_source NoMap.target using NoMap.verifiedCertificate as traced

-- Change the independent peripheral's driver payload, RAM size, clock
-- and hart ID. The launch plan must use the new ID and the new RAM.
private def edits (base : File) : Option File := do
  let moved ← withId base 0 13
  let clock ← withTimebase moved 12000000
  return withBank clock ⟨0x80000000,2^28⟩

elab "observed_target% " src:ident : term => do
  let some dt := edits (← embedded src) | throwError "Bad observed DTB fixture"
  return M0.Regression.fileExpr dt

private def renamed := Edit.write tree 136 4 0x62617200
def target : File := observed_target% renamed
def other : File := observed_target% NoMap.target
example : edits renamed = some target := by kernel_rfl
example : edits NoMap.target = some other := by kernel_rfl

verify_input target using_observed [NoMap.target => traced, tree => selected] as hit
verify_input other using_observed [NoMap.target => traced] as replay

private def updated (p : Proposal) :=
  p.resources.ids == [13] && p.resources.ram.size == 2^28 &&
    p.supervisor.isSome && p.reset.isSome

example : hitPlan.any updated = true := by kernel_rfl
example : replayPlan.any updated = true := by kernel_rfl

elab "observed_inactive%" : term => do
  let some dt := withStatus NoMap.target 0 false | throwError "Missing CPU slot"
  return M0.Regression.fileExpr dt

def inactive : File := observed_inactive%
example : withStatus NoMap.target 0 false = some inactive := by kernel_rfl
example : agrees (scanMask NoMap.target) NoMap.target inactive = true := by kernel_rfl
example : Observed.accepts NoMap.target inactive = false := by kernel_rfl

private theorem layouts : VerifiedLayouts image [NoMap.target] := VerifiedLayouts.single NoMap.profile

verify_input inactive using_observed [NoMap.target => traced]
    otherwise [NoMap.target] layouts as miss

example : missPlan.map (fun p => (p.resources.ids,p.supervisor,p.reset)) =
    some ([],none,none) := by kernel_rfl

run_cmd do
  for (name,source) in [(``hitFile,``selected),(``replayFile,``traced)] do
    let some body := (← getConstInfo name).value? (allowOpaque := true)
      | throwError "Missing observed proof body"
    unless body.getUsedConstants.contains source do
      throwError "{name} did not use {source}"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``selected,``traced,``hit,``replay,``miss] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.ObservedChecks
