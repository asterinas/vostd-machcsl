import Verification.M0.Regression.Board
import M0.Safety.Hardware
import Verification.M0.Platforms

/-! Resolve sparse physical IDs by slot number, with arbitrary clock,
disabled ID and unobserved device data. All runtime checks below are
on the declared resources, without unfolding a generated DTB. -/
namespace M0.HardwareChecks
open MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks
open M0.Artifact (image code)
open Family

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private def table : CpuTable dt4 := (CpuTable.read dt4).get (by kernel_rfl)
private theorem valid : table.Valid := by decide +kernel
private theorem fullSize : (Fdt.memoryWidths dt4).size ≠ .one := by decide +kernel
private theorem covered : Payloads.protects dt4 = true := by kernel_rfl
private theorem source : Uniform image dt4 := Platforms.layouts dt4 (.tail _ (.tail _ (.head _)))
private theorem slots : table.rows.length = 4 := by kernel_rfl

private def bank : RamBank := ⟨0x80000000,64 * 2^20⟩
private def board : MachineConfig := Regression.machineAt 16 (8 * 1024)
regression_board board

private def stub : Reset.Args := regression_stub 13 0x3e00

def profile (clock disabled : BitVec 32) : Hardware :=
  ⟨bank,clock,(fun | 0 => 15 | 1 => 13 | 2 => disabled | _ => 9),fun i => i != 2⟩

variable (clock disabled : BitVec 32) (xs : List (Payloads.Update dt4))

private theorem ids : (profile clock disabled).resources table.rows.length = ⟨bank,[15,13,9]⟩ := by
  rw [slots]
  rfl

theorem decoded :
    Runtime.discover (table.patched (profile clock disabled) xs) = some ⟨bank,[15,13,9]⟩ := by
  have bounds : (profile clock disabled).encodable (Fdt.memoryWidths dt4) := by
    rw [show Fdt.memoryWidths dt4 = .wide by kernel_rfl]
    change bank.base < 2^64 ∧ bank.size < 2^64
    decide
  rw [table.decode_patched _ source valid covered bounds,ids]

example : ¬ (Resources.mk bank [15,13,9]).Fits machine image dt4 0x83e00000 0x200000 11 := by
  decide +kernel
example : ¬ (Resources.mk bank [15,13,13]).Fits machine image dt4 0x83e00000 0x200000 13 := by
  decide +kernel

/-- Check the AP allocation at four enabled harts once. The mask,
clock, payload list and the selected slot remain symbolic. -/
def policy (clock : BitVec 32) (enabled : Nat → Bool) : Hardware :=
  ⟨bank,clock,(fun i => BitVec.ofNat 32 (15 - 2 * i)),enabled⟩

private theorem capacity :
    LaunchCapacity machine image dt4.size bank 4 0x83e00000 0x200000 := by
  decide +kernel

private theorem selected (enabled : Nat → Bool) (i : Nat) (slot : i < 4)
    (on : enabled i = true) :
    ((policy clock enabled).resources table.rows.length).Fits machine image dt4
      0x83e00000 0x200000 ((policy clock enabled).hartId i).toNat := by
  rw [slots]
  apply (policy clock enabled).fits capacity _ _ slot on
  · change [15,13,11,9].Nodup
    decide
  · change ∀ id ∈ [15,13,11,9], id < 16
    decide

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem supervisor :
    SupervisorSafety (GF := GF) image (table.patched (profile clock disabled) xs)
      0x83e00000 0x200000 9 := by
  apply table.supervisor _ code.onBoard source valid covered (fun h => (fullSize h).elim)
  rw [ids]
  decide +kernel

theorem reset :
    ResetSafety (GF := GF) image (table.patched (profile clock disabled) xs) 0x200000 stub := by
  apply table.reset _ code.onBoard source valid covered (fun h => (fullSize h).elim)
  rw [ids]
  decide +kernel

theorem any_mask (enabled : Nat → Bool) (i : Nat) (slot : i < 4) (on : enabled i = true) :
    SupervisorSafety (GF := GF) image (table.patched (policy clock enabled) xs)
      0x83e00000 0x200000 ((policy clock enabled).hartId i).toNat :=
  table.supervisor _ code.onBoard source valid covered (fun h => (fullSize h).elim)
    (selected clock enabled i slot on) xs

theorem reset_any_mask (enabled : Nat → Bool) (on : enabled 1 = true) :
    ResetSafety (GF := GF) image (table.patched (policy clock enabled) xs) 0x200000 stub := by
  apply table.reset _ code.onBoard source valid covered (fun h => (fullSize h).elim)
  exact selected clock enabled 1 (by decide) on

end M0.HardwareChecks
