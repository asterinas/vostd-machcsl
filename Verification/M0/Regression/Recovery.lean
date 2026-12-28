import Verification.M0.Regression.Platforms
import Verification.M0.Rebuild
import Verification.M0.External

/-! The template list contains other slot counts. The second entry
matches an independent target with a disabled CPU, sparse IDs, a new
clock frequency, a different RAM bank and a changed model string. -/
namespace M0.RecoveryChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def candidate : File := Edit.put PlatformChecks.target 136 82

verify_input candidate using [dt1,dt2,dt4,dt8] Platforms.layouts as found

private theorem source : Uniform image dt2 := Platforms.layouts dt2 (.tail _ (.head _))
private theorem valid : foundTable.Valid := by decide +kernel
private theorem accepted : foundTable.accepts candidate = true := by kernel_rfl
private theorem bounds : Payloads.Copyable dt2 := by decide +kernel

example : foundTable.report candidate =
    ⟨⟨0x80000000,2^33⟩,12000000,[(3,false),(13,true)]⟩ := by kernel_rfl
example : foundPlan.map (fun p => p.resources.ids) = some [13] := by kernel_rfl
example : foundTable.accepts (Edit.put candidate 0 0) = false := by kernel_rfl
example : foundTable.accepts (Edit.put candidate 696 0x78) = false := by kernel_rfl

theorem reproduced : SameBytes (foundTable.reconstruct candidate bounds) candidate :=
  foundTable.reconstructs source valid bounds accepted

-- Restoring the original model string preserves observations but does
-- not reproduce every byte. The complete editor must copy the payloads.
example : (foundTable.rebuild candidate []).byte 136 ≠ candidate.byte 136 := by decide +kernel
example : (foundTable.reconstruct candidate bounds).byte 136 = 82 := by
  rw [reproduced.2]
  kernel_rfl

example : (replan candidate foundPlan (some 3) none).map
    (fun p => (p.supervisor,p.reset)) = some (none,none) := by kernel_rfl
example : (replan candidate foundPlan (some 13) (some 0x200000)).map
    (fun p => (p.supervisor.isSome,p.reset.isSome)) = some (true,true) := by kernel_rfl

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem arbitrary_payloads (xs : List (Payloads.Update dt2)) (wanted reserve : Option Nat) :
    let hw := foundTable.recover candidate
    let answer := some (planFor dt2 (hw.resources foundTable.rows.length) wanted reserve)
    Result (GF := GF) candidate wanted reserve answer ∧
    Result (GF := GF) (foundTable.patched hw xs) wanted reserve answer :=
  rebuild_results foundTable source valid (by decide +kernel) accepted xs

theorem selected (wanted reserve : Option Nat) :
    Result (GF := GF) candidate wanted reserve (replan candidate foundPlan wanted reserve) :=
  foundFile.request foundPlan_eq wanted reserve

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``reproduced,``found,``arbitrary_payloads,``selected] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.RecoveryChecks
