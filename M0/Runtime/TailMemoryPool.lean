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
  h.takeSlots Tail.staticSlots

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
  exact (find.slots staticSlots) n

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

/-- Open the ELF slots in proof order. Only their disjointness matters.
Padding between them remains available in the residual pool. -/
private theorem takeBlocks (img : Image) (firmware : BootImage)
    (r : FreeRAM) (xs : Slots)
    (inside : ∀ q ∈ xs, i.config.kernelFloor ≤ q.1.toNat ∧ q.1.toNat + q.2 ≤ pa.toNat)
    (ok : r.slotsOK xs = true) :
    let real := i.initial img firmware
    real.pool r.free ⊢@{IProp GF}
      owns (xs.map fun q => ⟨q.1,q.2,Tail.fromImage img q.1⟩) ∗
      real.pool (r.takeSlots xs).free := by
  induction xs generalizing r with
  | nil =>
    exact ((i.initial img firmware).pool_restrict (fun _ hp => hp.1)).trans emp_sep.2
  | cons q xs ih =>
    simp only [FreeRAM.slotsOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨all,pairs⟩ := ok
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp pairs
    obtain ⟨lo,hi⟩ := inside q List.mem_cons_self
    have first := i.takeBlock (GF := GF) img firmware r q.1 q.2 lo hi (all q List.mem_cons_self)
    have remaining : (r.takeRange q.1 q.2).slotsOK xs = true := by
      simp only [FreeRAM.slotsOK,FreeRAM.takeRange,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
      exact ⟨fun t ht => ⟨all t (List.mem_cons_of_mem _ ht),apart t ht⟩,rest⟩
    have tail := ih _ (fun t ht => inside t (List.mem_cons_of_mem _ ht)) remaining
    have keep : ∀ p, (r.takeSlots (q::xs)).free p →
        ((r.takeRange q.1 q.2).takeSlots xs).free p := by
      rintro p ⟨hp,h⟩
      exact ⟨⟨hp,h q List.mem_cons_self⟩,fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
    dsimp only at tail ⊢
    iintro H
    icases first $$ H with ⟨Hq,H⟩
    icases tail $$ H with ⟨Hxs,H⟩
    isplitl [Hq Hxs]
    · simp only [List.map_cons,owns,Span.own]
      iframe Hq Hxs
    iapply (i.initial img firmware).pool_restrict keep $$ H

theorem takeTail (img : Image) (hc : Parser img) (fits : img.fits i.config = true)
    (ok : i.tailOK img = true) (firmware : BootImage) :
    let real := i.initial img firmware
    real.pool (afterFind (onceRAM pa dt)).free ⊢@{IProp GF}
      block Tail.deepPA Tail.deepSize (Tail.fromImage img Tail.deepPA) ∗
      block Tail.dataPA Tail.dataSize (Tail.fromImage img Tail.dataPA) ∗
      block Tail.idPA 8 (Tail.fromImage img Tail.idPA) ∗
      block Tail.countPA 4 (Tail.fromImage img Tail.countPA) ∗
      block Tail.loggerPA 16 (Tail.fromImage img Tail.loggerPA) ∗
      block Tail.apPA (Tail.apSize i.config) (Tail.fromImage img Tail.apPA) ∗
      real.pool i.tailPool.free := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h := (i.keepImage hc fits).afterFind
  have top := i.afterBssEnd hc fits
  have bounds : Tail.staticSlots.all (fun q => decide (Tail.deepPA.toNat ≤ q.1.toNat ∧
      q.1.toNat + q.2 ≤ Bss.startPA.toNat + Bss.size)) = true := by decide +kernel
  have fixed := i.takeBlocks (GF := GF) img firmware _ Tail.staticSlots (by
    intro q hq
    obtain ⟨low,high⟩ := of_decide_eq_true (List.all_eq_true.mp bounds q hq)
    exact ⟨Nat.le_trans ok.1.2 low,Nat.le_trans high top⟩)
    (h.slotsOK _ (by decide +kernel))
  have a := i.takeBlock (GF := GF) img firmware _ Tail.apPA (Tail.apSize i.config)
    (Nat.le_trans ok.1.2 (by decide +kernel)) ok.2
    (i.keepsToBlob.afterFind.takeData _ _ ok.2 (Tail.freeAP _))
  dsimp only at fixed a ⊢
  unfold tailPool Tail.takeData
  unfold Tail.takeData at a
  unfold Tail.staticSlots Tail.globalSlots at fixed a ⊢
  simp only [List.map_cons,List.map_nil,owns,Span.own] at fixed
  iintro H
  icases fixed $$ H with ⟨⟨Hs,Hd,Hid,Hcpu,Hlog,_⟩,H⟩
  icases a $$ H with ⟨Ha, H⟩
  iframe Hs Hd Hid Hcpu Hlog Ha
  iexact H

end M0.Runtime.Input
