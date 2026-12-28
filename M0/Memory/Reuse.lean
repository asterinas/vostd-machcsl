import M0.Runtime.Early.EarlySchedule
import M0.Memory.Init.InitMemData

/-! Two adjacent RVC sites may share fetch bytes, even if they occur
in different proofs. Reuse the overlapping read-only resources and
remove only previously unowned instruction bytes from free RAM. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000

def unread (rows : Switch.Code) (shared : List PAddr) : List PAddr :=
  (codeBytes (Mapped.pcs rows)).filter (fun a => !shared.contains a)

def SharedCode [platform : Board] (old : Switch.Code) (shared : List PAddr) : Prop :=
  ∀ a ∈ shared, ∃ pc ∈ Mapped.pcs old, inRam pc 4 ∧ a ∈ BootImage.window pc 4

/-- Check availability against a small collection of free intervals.
The intervals themselves need not all be consumed. -/
theorem FreeRAM.freshBytes (r : FreeRAM) (ranges : Slots) (rows : Switch.Code)
    (shared : List PAddr) (hf : ranges.all (fun q => r.allows q.1 q.2) = true)
    (cover : (unread rows shared).all (fun a => ranges.any (fun q =>
      q.1.toNat ≤ a.toNat && a.toNat < q.1.toNat + q.2)) = true) :
    ∀ a ∈ unread rows shared, r.free a.toNat := by
  intro a ha
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover a ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact r.sound (List.all_eq_true.mp hf q hq) _ he.1 he.2

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem Image.previousByte (img : Image) (old : Switch.Code) (a pc : PAddr)
    (hp : pc ∈ Mapped.pcs old) (hr : inRam pc 4) (ha : a ∈ BootImage.window pc 4) :
    windows (GF := GF) img old ⊢ imgByte a (img.boot.byte a.toNat) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  rw [img.byte_of_readLE _ _ hr j (List.mem_range.mp hj)]
  have bytes : windows (GF := GF) img old ⊢ imgBytes (phys x.1) 4 (img.word (phys x.1).toNat) := by
    clear hp
    induction old with
    | nil => contradiction
    | cons y old ih =>
      obtain ⟨p, row⟩ := y
      rw [windows, MachCSL.Binary.windows]
      rcases List.mem_cons.mp hx with rfl | hm
      · iintro ⟨H, _⟩
        iexact H
      iintro ⟨_, H⟩
      iapply ih hm $$ H
  refine BI.Entails.trans bytes ?_
  unfold imgBytes
  exact BigSepL.bigSepL_mem hj

theorem Image.mergeBytes (img : Image) (old rows : Switch.Code) (shared : List PAddr)
    (hs : SharedCode old shared) :
    windows img old ∗ img.boot.frozen (unread rows shared) ⊢@{IProp GF}
      img.boot.frozen (codeBytes (Mapped.pcs rows)) := by
  letI : Intuitionistic (PROP := IProp GF)
      iprop(windows img old ∗ img.boot.frozen (unread rows shared)) := ⟨intuitionistic_alias⟩
  conv => rhs; unfold BootImage.frozen
  apply BigSepL.bigSepL_intro
  intro k a ha
  by_cases hit : a ∈ shared
  · obtain ⟨pc, hp, hr, hm⟩ := hs a hit
    iintro ⟨H, _⟩
    iapply img.previousByte old a pc hp hr hm $$ H
  have hm : a ∈ unread rows shared :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? ha, by simp [hit]⟩
  iintro ⟨_, H⟩
  iapply img.boot.frozen_at hm $$ H

theorem Image.extendCode (img : Image) {real : BootImage} (hl : img.Loaded real)
    {free : Nat → Prop} (old rows : Switch.Code) (shared : List PAddr)
    (h : img.codeLayout rows = true) (hs : SharedCode old shared)
    (hf : ∀ a ∈ unread rows shared, free a.toNat) :
    windows img old ∗ real.pool free ⊢@{IProp GF}
      |==> (windows img rows ∗ real.pool (afterRows free rows)) := by
  simp only [codeLayout, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have hr := fun a ha => (h a ha).1
  have bytes (a : PAddr) (ha : a ∈ unread rows shared) :
      ∃ pc ∈ Mapped.pcs rows, pc.toNat ≤ a.toNat ∧ a.toNat < pc.toNat + 4 := by
    obtain ⟨pc, hp, hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp ha).1
    exact ⟨pc, hp, (BootImage.mem_window (hr _ hp)).mp hm⟩
  have hv : ∀ a ∈ unread rows shared, inRam a 1 ∧ free a.toNat := by
    intro a ha
    obtain ⟨pc, hp, lo, hi⟩ := bytes a ha
    have hra := hr _ hp
    exact ⟨by unfold inRam at hra ⊢; omega, hf _ ha⟩
  have hk : ∀ p, afterRows free rows p → free p ∧ ∀ a ∈ unread rows shared, a.toNat ≠ p := by
    intro p hk
    refine ⟨hk.1, ?_⟩
    intro a ha
    obtain ⟨pc, hp, lo, hi⟩ := bytes a ha
    have := hk.2 pc hp
    omega
  have hboot : ∀ a ∈ unread rows shared, real.byte a.toNat = img.boot.byte a.toNat := by
    intro a ha
    obtain ⟨pc, hp, lo, hi⟩ := bytes a ha
    obtain ⟨s, hs, ⟨⟨_, he⟩, _⟩, ht⟩ := (h pc hp).2
    exact hl.agrees hs he ht _ lo hi
  iintro ⟨Hold, H⟩
  imod (real.pool_freeze _ hv hk) $$ H with ⟨Hf, H⟩
  imodintro
  iframe H
  iapply img.mapped_windows rows hr (fun _ h => h)
  iapply img.mergeBytes old rows shared hs
  iframe Hold
  iapply real.frozen_agree img.boot hboot $$ Hf

end M0
