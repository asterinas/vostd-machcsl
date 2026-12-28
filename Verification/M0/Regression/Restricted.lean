import Verification.M0.Regression.RestrictedSource
import Verification.M0.Output

/-! Use an all-disabled template to launch two CPUs. Neither was
active in the representative. The incompatible first CPU must stay
disabled, and the original template admits no launch. -/
namespace M0.RestrictedChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def switched (dt : File) : Option File := do
  let a ← withStatus dt 2 true
  let on ← withStatus a 3 true
  let b ← withId on 3 13
  let c ← withTimebase b 12000000
  return withBank c ⟨0x80000000,2^33⟩

elab "switched_cpus%" : term => do
  let some f := switched source | throwError "bad DTB fixture"
  return M0.Regression.fileExpr f

def target : File := switched_cpus%
example : switched source = some target := by kernel_rfl
def unsupported := (withStatus target 0 true).get (by decide +kernel)

example : Runtime.discover sourceProfileRepresentative =
    some ⟨⟨0x80000000,2^27⟩,[1]⟩ := by kernel_rfl
example : sourceProfileExtra = [1096,1496,1896] := by kernel_rfl
example : (propose source).map (fun p => (p.supervisor,p.reset)) = some (none,none) := by
  kernel_rfl

theorem noSourceLaunch (m : MachineConfig) (img : Image) (fw : Nat) :
    (∀ pa hid, ¬ LaunchConditions m img source pa fw hid) ∧
    (∀ a, ¬ ResetConditions m img source fw a) :=
  noLaunch_of_empty empty rfl m img fw

example : Restricted.accepts source target = false := by kernel_rfl

verify_input target using_restricted source, sourceProfile as selected

example : Runtime.discover target = some ⟨⟨0x80000000,2^33⟩,[2,13]⟩ := by kernel_rfl
example : selectedPlan.map (fun p => (p.supervisor.isSome,p.reset.isSome)) = some (true,true) := by
  kernel_rfl
example : Raw.compatible source unsupported = true := by kernel_rfl
example : Restricted.accepts source unsupported sourceProfileExtra = false := by kernel_rfl
example : Restricted.accepts source (Edit.put target 852 97) sourceProfileExtra = false := by kernel_rfl

-- Replace Zfa by Zfh on the remaining three CPUs as well. Without
-- a usable representative no parser template should be synthesized.
elab "blocked_cpus%" : term => do
  let blocked := [1252,1652,2052].foldl (fun dt i => Edit.put dt i 104) source
  return M0.Regression.fileExpr blocked

private def blocked : File := blocked_cpus%

/-- error: No CPU slot supplied a usable ISA representative -/
#guard_msgs in
verify_restricted_source blocked as blockedFile, blockedProfile

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
  [MachGS hlc GF] [CurCtx]

theorem log : LogSafety (GF := GF) target := selectedFile.log

theorem reuse {dt : File} (ok : Restricted.accepts source dt sourceProfileExtra = true) :
    LogSafety (GF := GF) dt :=
  (BootFile.of_restricted sourceProfile ok).log

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``noSourceLaunch, ``sourceProfile, ``selectedFile, ``selected, ``log, ``reuse] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.RestrictedChecks
