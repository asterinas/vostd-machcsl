import M0.Runtime.TailMemoryBase

/-! Transfer the fixed image reservations to the actual machine. AP
storage is taken above the linked image, below the live device tree,
and only for the number of enabled harts in this boot. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt M0.Early

set_option maxHeartbeats 7000000
set_option maxRecDepth 65536

namespace KeepsBelow
variable {r s : FreeRAM} {limit : Nat}

theorem afterFind (h : KeepsBelow r s limit) :
    KeepsBelow (Input.afterFind r) (Input.afterFind s) limit :=
  (((((h.takeRows rows).takeSlots stackSlots).takeRows Chosen.code).takeRange
      initStackPA initStackSize).takeRange initRoPA initRoSize).takeRows Find.code

theorem takeData (h : KeepsBelow r s limit) :
    KeepsBelow (Tail.takeData r) (Tail.takeData s) limit :=
  ((h.takeRange Tail.deepPA Tail.deepSize).takeRange Tail.dataPA Tail.dataSize).takeRange
    Tail.countersPA Tail.countersSize

end KeepsBelow

namespace Tail

theorem above : Bss.startPA.toNat + Bss.size ≤ apPA.toNat := by decide +kernel

private def FreeAbove (r : FreeRAM) := ∀ n, r.allows apPA n = true

private theorem FreeAbove.code {r : FreeRAM} (h : FreeAbove r) (xs : Switch.Code)
    (le : (pcs xs).all (fun a => decide (a.toNat + 4 ≤ apPA.toNat)) = true := by decide +kernel) :
    FreeAbove (r.takeRows xs) := by
  intro n
  simp only [FreeRAM.takeRows, avoids, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at le ⊢
  exact ⟨h n, fun a ha => Or.inl (le a ha)⟩

private theorem FreeAbove.slots {r : FreeRAM} (h : FreeAbove r) (xs : Slots)
    (le : xs.all (fun a => decide (a.1.toNat + a.2 ≤ apPA.toNat)) = true := by decide +kernel) :
    FreeAbove (r.takeSlots xs) := by
  intro n
  simp only [FreeRAM.takeSlots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at le ⊢
  exact ⟨h n, fun a ha => Or.inl (le a ha)⟩

private theorem FreeAbove.range {r : FreeRAM} (h : FreeAbove r) (a : PAddr) (n : Nat)
    (le : a.toNat + n ≤ apPA.toNat := by decide +kernel) : FreeAbove (r.takeRange a n) :=
  fun j => (Bool.and_eq_true _ _).mpr ⟨h j, decide_eq_true (Or.inl le)⟩

theorem freeAP (n : Nat) : tailStatic.allows apPA n = true := by
  have h : FreeAbove parserRAM.takeSbi.takeParser := fun j => kernelMemory.free _ j above
  have call := ((h.code rows).slots stackSlots).code Chosen.code
  have find := ((call.range initStackPA initStackSize).range initRoPA initRoSize).code Find.code
  exact (((find.range deepPA deepSize).range dataPA dataSize).range countersPA countersSize) n

end Tail

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

/-- Allocation checks for code can be discharged once, independent of
the DTB, AP count, hardware bank and firmware overlay. -/
theorem tailKeeps {img : Image} (hc : Parser img) (fits : img.fits i.config = true) :
    KeepsBelow tailStatic i.tailPool (Bss.startPA.toNat + Bss.size) :=
  (i.keepImage hc fits).afterFind.takeData.reserve Tail.apPA _ Tail.above

include i in
private theorem keepsToBlob :
    KeepsBelow parserRAM.takeSbi.takeParser (onceRAM pa dt) pa.toNat := by
  have top : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at top
  have bound : pa.toNat + dt.size < 2^64 := Nat.lt_of_le_of_lt top.2 i.supported.valid.top
  have len : 40 ≤ dt.size := i.supported.valid.header
  have same : KeepsBelow parserRAM.takeSbi.takeParser parserRAM.takeSbi.takeParser pa.toNat :=
    fun _ _ _ h => h
  exact (same.reserve pa 40 (Nat.le_refl _)).reserve (pa + 40) (dt.size - 40) (by simp; omega)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- The physical interval between the low firmware and the DTB comes
from the initialized boot image, including padding outside PT_LOAD
segments. This gives the actual values of any such bytes. -/
private theorem takeBlock (img : Image) (firmware : BootImage)
    (r : FreeRAM) (a : PAddr) (n : Nat) (lo : i.config.kernelFloor ≤ a.toNat)
    (hi : a.toNat + n ≤ pa.toNat) (hf : r.allows a n = true) :
    let real := i.initial img firmware
    real.pool r.free ⊢@{IProp GF}
      block a n (Tail.fromImage img a) ∗ real.pool (r.takeRange a n).free := by
  have hr : inRam a n := by
    apply i.supported.bank.contains
    change i.config.ram.base ≤ a.toNat ∧ a.toNat + n ≤ i.config.ram.limit
    have hp : pa.toNat < i.config.ram.limit := i.placement
    unfold BootConfig.kernelFloor at lo
    omega
  refine (i.initial img firmware).pool_bytes curCtx a _ n hr ?_ (r.sound hf) (fun _ hp => hp)
  intro j hj
  rw [(BootImage.ram_offset hr j hj).2]
  simp only [initial, Tail.fromImage, ite_eq_right (show ¬(pa.toNat ≤ a.toNat + j ∧
    a.toNat + j < pa.toNat + dt.size) by omega),
    ite_eq_left (show i.config.kernelFloor ≤ a.toNat + j ∧ a.toNat + j < pa.toNat by omega)]

theorem takeTail (img : Image) (hc : Parser img) (fits : img.fits i.config = true)
    (ok : i.tailOK img = true) (firmware : BootImage) :
    let real := i.initial img firmware
    real.pool (afterFind (onceRAM pa dt)).free ⊢@{IProp GF}
      block Tail.deepPA Tail.deepSize (Tail.fromImage img Tail.deepPA) ∗
      block Tail.dataPA Tail.dataSize (Tail.fromImage img Tail.dataPA) ∗
      block Tail.countersPA Tail.countersSize (Tail.fromImage img Tail.countersPA) ∗
      block Tail.apPA (Tail.apSize i.config) (Tail.fromImage img Tail.apPA) ∗
      real.pool i.tailPool.free := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h := (i.keepImage hc fits).afterFind
  have top := i.afterBssEnd hc fits
  have s := i.takeBlock (GF := GF) img firmware _ Tail.deepPA Tail.deepSize ok.1.2
    (Nat.le_trans (by decide +kernel) top)
    (h _ _ (by decide +kernel) (by decide +kernel))
  have d := i.takeBlock (GF := GF) img firmware _ Tail.dataPA Tail.dataSize
    (Nat.le_trans ok.1.2 (by decide +kernel)) (Nat.le_trans (by decide +kernel) top)
    (h.takeRange Tail.deepPA Tail.deepSize _ _ (by decide +kernel) (by decide +kernel))
  have counters := i.takeBlock (GF := GF) img firmware _ Tail.countersPA Tail.countersSize
    (Nat.le_trans ok.1.2 (by decide +kernel)) (Nat.le_trans (by decide +kernel) top)
    ((h.takeRange Tail.deepPA Tail.deepSize).takeRange Tail.dataPA Tail.dataSize
      _ _ (by decide +kernel) (by decide +kernel))
  have a := i.takeBlock (GF := GF) img firmware _ Tail.apPA (Tail.apSize i.config)
    (Nat.le_trans ok.1.2 (by decide +kernel)) ok.2
    (i.keepsToBlob.afterFind.takeData _ _ ok.2 (Tail.freeAP _))
  dsimp only at s d counters a ⊢
  unfold Tail.takeData at a
  unfold tailPool Tail.takeData
  iintro H
  icases s $$ H with ⟨Hs, H⟩
  icases d $$ H with ⟨Hd, H⟩
  icases counters $$ H with ⟨Hc, H⟩
  icases a $$ H with ⟨Ha, H⟩
  iframe Hs Hd Hc Ha
  iexact H

end M0.Runtime.Input
