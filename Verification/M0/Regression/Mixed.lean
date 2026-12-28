import Verification.M0.External
import Verification.M0.Output
import Verification.M0.Regression.Relocated
import Verification.M0.Regression.Single
import Verification.M0.Regression.Width
import Verification.M0.Regression.Extensions
import Verification.M0.Regression.Platforms

/-! One theorem for ordinary, reordered, widened, shifted and topology-free inputs. -/
namespace M0.Mixed
open M0.Artifact (image)
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def inputs : List File :=
  [NoMap.target,WidthProbe.target,Shifted.target,ExtensionChecks.moved,dt1,dt2,dt4,dt8]

theorem checked : VerifiedLayouts image inputs :=
  .cons NoMap.profile (.cons WidthProbe.profile (.cons Shifted.profile
    (.cons ExtensionChecks.profile Platforms.layouts)))

/-- These bytes differ from every source. The table lookup uses the
third template and must observe the new hart ID and RAM bank. -/
def other := Shifted.table.file ⟨⟨0x80000000,2^40⟩,10000000,fun _ => 13,fun _ => true⟩

verify_input other using
  [NoMap.target,WidthProbe.target,Shifted.target,ExtensionChecks.moved,dt1,dt2,dt4,dt8]
  checked as selected

example : selectedPlan.map (·.resources) = some ⟨⟨0x80000000,2^40⟩,[13]⟩ := by kernel_rfl
example : selectedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl

example : Runtime.SupportedDTB inputs (withBank WidthProbe.target ⟨0x80000000,2^40⟩) :=
  by decide +kernel

theorem launch [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} (ok : Runtime.SupportedDTB inputs dt) (wanted reserve : Option Nat) :
    Result (GF := GF) dt wanted reserve (propose dt wanted reserve) :=
  (BootFile.reuse checked ok).result

theorem logForLayouts [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} (ok : Runtime.SupportedDTB inputs dt) : LogSafety (GF := GF) dt :=
  (BootFile.reuse checked ok).log

theorem logForTarget [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] : LogSafety (GF := GF) other :=
  BootFile.log selectedFile

run_cmd do
  let deps ← Lean.collectAxioms ``launch
  let deps := deps ++ (← Lean.collectAxioms ``selected)
  let deps := deps ++ (← Lean.collectAxioms ``logForLayouts) ++ (← Lean.collectAxioms ``logForTarget)
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Mixed layouts added proof dependencies {extra}"

end M0.Mixed
