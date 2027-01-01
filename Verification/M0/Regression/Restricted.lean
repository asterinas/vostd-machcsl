import Verification.M0.Regression.Audit
import Verification.M0.Regression.RestrictedSource
import Verification.M0.Output

/-! The first editable CPU has no ISA properties. It can represent
the all-disabled template and leaves the masks unchanged. The following
Zfh and Zfa slots exercise an actual intersection. -/
namespace M0.RestrictedChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def switched (dt : File) : Option File := do
  let a ← withStatus dt 1 true
  let on ← withStatus a 3 true
  let b ← withId on 3 13
  let c ← withTimebase b 12000000
  return withBank c ⟨0x80000000,2^33⟩

elab "switched_cpus%" : term => do
  let some f := switched source | throwError "bad DTB fixture"
  return M0.Regression.fileExpr f

def target : File := switched_cpus%
example : switched source = some target := by kernel_rfl
def withFirst := (withStatus target 0 true).get (by decide +kernel)

example : Runtime.discover sourceProfileRepresentative =
    some ⟨⟨0x80000000,2^27⟩,[0]⟩ := by kernel_rfl
example : sourceProfileActiveISA.steps.filterMap
    (fun | .choice r => some r.pos | _ => none) = [696,1096,1496,1896] := by kernel_rfl
example : sourceProfileActiveISA.result source sourceProfileRepresentative =
    Feature.Masks.initial := by kernel_rfl
example : sourceProfileActiveISA.result source ((withStatus source 1 true).get (by decide +kernel)) =
    ⟨0x27e5c80011ad,0x20250014⟩ := by kernel_rfl
example : sourceProfileActiveISA.result source target =
    ⟨0x27e5c80011ad,0x20250010⟩ := by kernel_rfl
example : (propose source).map (fun p => (p.supervisor,p.reset)) = some (none,none) := by
  kernel_rfl

theorem noSourceLaunch (m : MachineConfig) (img : Image) (fw : Nat) :
    (∀ pa hid, ¬ LaunchConditions m img source pa fw hid) ∧
    (∀ a, ¬ ResetConditions m img source fw a) :=
  noLaunch_of_empty empty rfl m img fw

def permitted (tree : File) := Family.Mixed.accepts image source tree
  sourceProfileActiveCertificate.route.children sourceProfileActiveISA

example : permitted source = false := by kernel_rfl

verify_input target using_restricted source, sourceProfile as selected

example : Runtime.discover target = some ⟨⟨0x80000000,2^33⟩,[1,13]⟩ := by kernel_rfl
example : selectedPlan.map (fun p => (p.supervisor.isSome,p.reset.isSome)) = some (true,true) := by
  kernel_rfl
example : Raw.compatible source withFirst = true := by kernel_rfl
example : permitted withFirst = true := by kernel_rfl
example : Runtime.discover withFirst = some ⟨⟨0x80000000,2^33⟩,[0,1,13]⟩ := by kernel_rfl
example : sourceProfileActiveISA.result source withFirst =
    sourceProfileActiveISA.result source target := by kernel_rfl
example : permitted (Edit.put target 1252 97) = false := by kernel_rfl

-- "fail-01" fits in the original padded field. No status can be
-- toggled to "okay" or "ok" without changing its length.
elab "blocked_cpus%" : term => do
  let blocked := [696,1096,1496,1896].foldl (fun dt i =>
    Edit.write (Edit.write dt (i-8) 4 8) i 8 0x6661696c2d303100) source
  return M0.Regression.fileExpr blocked

private def blocked : File := blocked_cpus%

example : Runtime.discover blocked = some ⟨⟨0x80000000,2^27⟩,[]⟩ := by kernel_rfl

/-- error: No editable CPU slot supplied a usable ISA representative -/
#guard_msgs in
verify_restricted_source blocked as blockedFile, blockedProfile

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
  [MachGS hlc GF] [CurCtx]

theorem log : LogSafety (GF := GF) target := selectedFile.log

theorem reuse {dt : File} (ok : permitted dt = true) :
    LogSafety (GF := GF) dt :=
  (BootFile.of_mixed sourceProfile ok).log

run_cmd M0.Regression.audit [``noSourceLaunch, ``sourceProfile, ``selectedFile, ``selected, ``log, ``reuse]

end M0.RestrictedChecks
