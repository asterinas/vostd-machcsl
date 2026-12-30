import Verification.M0.Regression.Board
import M0.Safety.Hardware
import Verification.M0.Output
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

namespace Subpage

open M0.FileChecks

inductive Layout where
  | wrapped
  | fragmented
  | available
  | prefixPage

def pages : Layout → Nat
  | .wrapped => 161
  | .fragmented => 171
  | .available => 172
  | .prefixPage => 170

private def firmware : Layout → Nat
  | .prefixPage => 8 * 4096
  | _ => 4096

private def advertised (k : Layout) : RamBank := ⟨0x80200000 - firmware k,pages k * 4096⟩
private def hw (k : Layout) := { profile 10000000 11 with ram := advertised k }
private def target (k : Layout) := table.patched (hw k) []
private def pa (k : Layout) := BitVec.ofNat 64 ((advertised k).limit - 3*4096)
private def input (k : Layout) : Input machine (target k) (pa k) (firmware k) where
  resources := ⟨advertised k,[15,13,9]⟩
  decoded := by
    have enc : (hw k).encodable (Fdt.memoryWidths dt4) := by cases k <;> decide +kernel
    rw [target,table.decode_patched _ source valid covered enc,Hardware.resources,slots]
    rfl
  placement := by cases k <;> decide
  distinct := by cases k <;> decide
  present := by cases k <;> decide
  supported := by cases k <;> decide +kernel

private def cpu (k : Layout) : Fin (input k).config.harts := ⟨2,by change 2 < 3; decide⟩
private def launch (k : Layout) : Selection machine (target k) (pa k) (firmware k) 9 :=
  ⟨input k,cpu k,rfl⟩

omit [CurCtx] in
theorem numbers :
    let b := (input .wrapped).config
    b.harts = 3 ∧ b.dtbBytes = 5734 ∧ Input.mappedAll b ∧
    (Kspace.Refill.inputs b).total.toNat = 5 * 4096 ∧ Kspace.Refill.selected b = 32 ∧
    Kspace.Refill.recursive b ∧ Kspace.Refill.order b = 0xffffffff ∧
    Kspace.Refill.levels b = 239 ∧ Input.kspacePC b = KA.balanceToLocal := by
  dsimp only
  decide +kernel

omit [CurCtx] in
theorem adjacent :
    let a := (input .fragmented).config
    let b := (input .available).config
    Input.mappedAll a ∧ Input.mappedAll b ∧
    (Kspace.Refill.model a).amount.toNat = 15 * 4096 ∧
    (Kspace.Refill.model b).amount.toNat = 16 * 4096 ∧
    Kspace.Refill.selected a = 32 ∧ Kspace.Refill.selected b = 3 ∧
    Kspace.Table.Boot.active b ∧ Kspace.Table.Boot.stopSlot b = 263 ∧
    Kspace.Table.Replenish.order (Kspace.Refill.view b) = 18 ∧
    Kspace.Table.Replenish.failed (Kspace.Refill.view b) Kspace.Table.Boot.depth b.harts ∧
    Input.kspacePC a = KA.allocFailure ∧ Input.kspacePC b = KA.allocFailure := by
  dsimp only
  decide +kernel

omit [CurCtx] in
theorem fromPrefix :
    let b := (input .prefixPage).config
    Input.mappedAll b ∧ Kspace.Refill.granted b ∧
    Kspace.Refill.selected b = 3 ∧ Kspace.Refill.block b = 0x801f8000 ∧
    (Kspace.Refill.block b).toNat + 32768 = b.kernelFloor ∧
    ¬ Kspace.Table.Boot.Writable (Kspace.Refill.block b) ∧
    Input.kspacePC b = KA.memset := by
  dsimp only
  decide +kernel

/-- Only the third enabled hart takes steps. Hart IDs, DTB length
and distance from the end of RAM stay fixed across these layouts. -/
theorem supervisor (k : Layout) :
    (input k).descriptorsAt (cpu k) image ((input k).supervisorEntry (cpu k) image GF) := by
  have geo : Geometry.Suitable (input k).config := by cases k <;> decide +kernel
  have log : LogSafety (GF := GF) (target k) :=
    logsFor source (source.patched (table.compatible (hw k) source valid) [])
  exact KernelSafety.descriptors log.kernel (launch k) (by cases k <;> decide +kernel) geo

end Subpage

end M0.HardwareChecks
