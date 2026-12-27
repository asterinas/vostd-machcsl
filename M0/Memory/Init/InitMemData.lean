import M0.Memory.Init.InitMemBss

/-! Allocate the mixed-width stack slots and globals needed by compiled
Rust paths. An address can be claimed only once. Code may have overlapping
fetch windows inside one allocation, as for the assembly prefix. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

abbrev Slots := List (PAddr × Nat)

def Image.value (img : Image) (a : PAddr) (n : Nat) : BitVec (8 * n) :=
  BitVec.ofNat (8 * n) (readLE (fun x => (img.boot.byte x).toNat) a.toNat n)

def Image.slotsLayout [platform : Board] (img : Image) (xs : Slots) : Bool :=
  xs.all fun q => decide (inRam q.1 q.2) && img.dataLayout q.1 q.2 true

def afterSlots (free : Nat → Prop) (xs : Slots) (p : Nat) : Prop :=
  free p ∧ ∀ q ∈ xs, p < q.1.toNat ∨ q.1.toNat + q.2 ≤ p

/-- Track the remaining RAM together with a sound, executable check that
a requested window is disjoint from every prior allocation. -/
structure FreeRAM where
  free : Nat → Prop
  allows : PAddr → Nat → Bool
  sound : ∀ {a n}, allows a n = true → available free a n

def afterBss : FreeRAM := ⟨bssSpare, bssAvailable, available_bss⟩

def FreeRAM.takeRows (r : FreeRAM) (xs : Switch.Code) : FreeRAM where
  free := afterRows r.free xs
  allows a n := r.allows a n && avoids (Mapped.pcs xs) 4 a n
  sound := by
    intro a n h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (r.sound h1).after_rows h2

def FreeRAM.takeSlots (r : FreeRAM) (xs : Slots) : FreeRAM where
  free := afterSlots r.free xs
  allows a n := r.allows a n && xs.all (fun q => decide (apart q.1 q.2 a n))
  sound := by
    intro a n h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, apart] at h
    intro p lo hi
    refine ⟨r.sound h.1 p lo hi, ?_⟩
    intro q hq
    have := h.2 q hq
    omega

def FreeRAM.takeRange (r : FreeRAM) (a : PAddr) (n : Nat) : FreeRAM where
  free := afterRange r.free a n
  allows b m := r.allows b m && decide (apart a n b m)
  sound := by
    intro b m h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (r.sound h.1).after_range h.2

def FreeRAM.rowsOK (r : FreeRAM) (xs : Switch.Code) : Bool :=
  (Mapped.pcs xs).all fun pc => r.allows pc 4

def FreeRAM.slotsOK (r : FreeRAM) (xs : Slots) : Bool :=
  (xs.all fun q => r.allows q.1 q.2) &&
    decide (xs.Pairwise fun q t => apart q.1 q.2 t.1 t.2)

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem Image.reserve_code (img : Image) {real : BootImage} (hl : img.Loaded real)
    (r : FreeRAM) (rows : Switch.Code) (h : img.codeLayout rows = true)
    (hf : r.rowsOK rows = true) :
    real.pool r.free ⊢@{IProp GF}
      |==> (Mapped.windows img rows ∗ real.pool (r.takeRows rows).free) :=
  img.pool_mapped hl rows h (fun pc hp => r.sound (List.all_eq_true.mp hf pc hp))

variable [CurCtx]

def Image.slots (img : Image) (xs : Slots) : IProp GF := iprop%
  [∗list] q ∈ xs, bytesPointsTo q.1 q.2 (DFrac.own 1) (img.value q.1 q.2)

private theorem Image.pool_slots (img : Image) {real : BootImage} (hl : img.Loaded real)
    {free : Nat → Prop} (xs : Slots) (h : img.slotsLayout xs = true)
    (hd : xs.Pairwise (fun q t => apart q.1 q.2 t.1 t.2))
    (hf : ∀ q ∈ xs, available free q.1 q.2) :
    real.pool free ⊢@{IProp GF} img.slots xs ∗ real.pool (afterSlots free xs) := by
  induction xs generalizing free with
  | nil =>
    iintro H
    isplitr [H]
    · unfold slots
      exact BigSepL.bigSepL_nil_intro
    iapply real.pool_restrict (fun _ hp => hp.1) $$ H
  | cons q xs ih =>
    obtain ⟨a,n⟩ := q
    rw [slotsLayout, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hm⟩, ht⟩ := h
    obtain ⟨hq, hd'⟩ := List.pairwise_cons.mp hd
    have hw := real.pool_word (GF := GF) (free := free) (keep := afterRange free a n)
      curCtx a n (img.value a n) ha ((hl.data hm).read_bytes ha) (hf _ List.mem_cons_self)
      (fun _ hp => hp)
    have hf' : ∀ t ∈ xs, available (afterRange free a n) t.1 t.2 := by
      intro t hmem
      exact (hf t (List.mem_cons_of_mem _ hmem)).after_range (hq t hmem)
    have hrest : ∀ p, afterSlots free ((a,n) :: xs) p →
        afterSlots (afterRange free a n) xs p := by
      rintro p ⟨hp, hs⟩
      exact ⟨⟨hp, hs _ List.mem_cons_self⟩, fun t ht => hs t (List.mem_cons_of_mem _ ht)⟩
    iintro H
    icases hw $$ H with ⟨Hw, H⟩
    icases ih ht hd' hf' $$ H with ⟨Hxs, H⟩
    isplitr [H]
    · unfold slots
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hw]
      · simp only [BitVec.setWidth_eq]
        iexact Hw
      · iexact Hxs
    iapply real.pool_restrict hrest $$ H

theorem Image.reserve_slots (img : Image) {real : BootImage} (hl : img.Loaded real)
    (r : FreeRAM) (xs : Slots) (h : img.slotsLayout xs = true)
    (hf : r.slotsOK xs = true) :
    real.pool r.free ⊢@{IProp GF} img.slots xs ∗ real.pool (r.takeSlots xs).free := by
  simp only [FreeRAM.slotsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
  exact img.pool_slots hl xs h hf.2 (fun q hq => r.sound (hf.1 _ hq))

theorem Image.slots_cons (img : Image) (a : PAddr) (n : Nat) (xs : Slots) :
    img.slots (GF := GF) ((a,n) :: xs) =
      iprop(bytesPointsTo a n (DFrac.own 1) (img.value a n) ∗ img.slots xs) := by
  simp only [slots, Iris.Algebra.BigOpL.bigOpL_cons, BitVec.setWidth_eq]

theorem Image.slots_map (img : Image) (xs : List Nat) (a : Nat → PAddr) (n : Nat) :
    img.slots (GF := GF) (xs.map fun i => (a i, n)) =
      iprop([∗list] i ∈ xs, bytesPointsTo (a i) n (DFrac.own 1) (img.value (a i) n)) := by
  simp only [slots, BitVec.setWidth_eq]
  exact BigSepL.bigSepL_map (l := xs)
    (Φ := fun _ q => bytesPointsTo (GF := GF) q.1 q.2 (DFrac.own 1) (img.value q.1 q.2))
    (fun i => (a i, n))

end M0
