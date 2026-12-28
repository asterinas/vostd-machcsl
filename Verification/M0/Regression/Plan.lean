import Verification.M0.External
import Verification.M0.Fixtures

/-! Exercise exact placement at the last usable page of a small bank.
Then check a target where the first enabled CPU cannot be encoded in
the reset program. No actual machine is inferred from this synthetic
input, which also exercises failure on inconsistent resource lists. -/
namespace M0.PlannerChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open DtbPlacement
open M0.Artifact (image)

set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

private def small (bytes : Nat) := withBank dt1 ⟨0x80000000,bytes⟩
private def table : CpuTable dt2 := (CpuTable.read dt2).get (by kernel_rfl)
private def sparse (first second : BitVec 32) (mask : Nat → Bool := fun _ => true) :=
  table.file ⟨⟨0x80000000,2^40⟩,12000000,fun i => if i = 0 then first else second,mask⟩

private def result (dt : File) (wanted reserve : Option Nat := none) :=
  (propose dt wanted reserve).map fun p => (p.resources.required.harts,p.supervisor,p.reset)

example : result (small 0x494000) =
    some (1,some ⟨0x80491000,0⟩,some ⟨0x80491000,0⟩) := by kernel_rfl
example : result (small 0x493000) = some (1,none,none) := by kernel_rfl

example : result (sparse 4095 13) =
    some (4096,some ⟨0xc0147000,4095⟩,some ⟨0xc0147000,13⟩) := by kernel_rfl
example : result (sparse 4095 13) (some 4095) =
    some (4096,some ⟨0xc0147000,4095⟩,none) := by kernel_rfl
example : result (sparse 4095 13) (some 0) = some (4096,none,none) := by kernel_rfl
example : result (sparse 4095 13) none (some 0) = some (4096,none,none) := by kernel_rfl

example : result (sparse 13 13) = some (14,none,none) := by kernel_rfl
example : result (sparse 13 13 (· == 1)) =
    some (14,some ⟨0xc0147000,13⟩,some ⟨0xc0147000,13⟩) := by kernel_rfl
example : result (sparse 4095 13 (fun _ => false)) = some (0,none,none) := by kernel_rfl

end M0.PlannerChecks
