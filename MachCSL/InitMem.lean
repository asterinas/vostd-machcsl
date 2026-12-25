import MachCSL.Power
import MachCSL.BootMemory

/-! Partition the physical byte histories obtained at power-on.
Initially every RAM byte is available. An allocation takes ownership of
specific bytes, returning a pool for the remaining regions. Converting an
address to persistent code ownership removes it from the writable pool.
Overlapping instruction windows can then share those bytes. -/

namespace MachCSL.BootImage
open Iris Iris.BI Iris.ProofMode Iris.Std

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- Addresses in RAM satisfying `free` are still owned exclusively, at
their loaded values. The filter is on natural addresses to make range
and disjointness obligations independent of bit-vector arithmetic. -/
def pool (img : BootImage) (free : Nat → Prop) : IProp GF := iprop%
  ∃ m : MemF Hist, memCells (MachGS.era (hlc := hlc) (GF := GF)) m ∗
    ⌜∀ a : PAddr, inRam a 1 → free a.toNat →
      get? m a = some [⟨0, 0, img.byte a.toNat⟩]⌝

theorem pool_init (img : BootImage) (σ : MState) (hb : bootFacts img σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      img.pool (fun _ => True) := by
  unfold pool
  iintro H
  iexists σ.mem
  iframe H
  ipureintro
  intro a ha _
  exact (hb.history a).trans (ite_eq_left ha)

theorem pool_restrict (img : BootImage) {free keep : Nat → Prop}
    (h : ∀ p, keep p → free p) :
    img.pool free ⊢@{IProp GF} img.pool keep := by
  unfold pool
  iintro ⟨%m, Hm, %hm⟩
  iexists m
  iframe Hm
  ipureintro
  exact fun a ha hk => hm a ha (h _ hk)

/-- Remove a single byte, preserving the full histories for the frame. -/
theorem pool_take (img : BootImage) {free keep : Nat → Prop} (a : PAddr)
    (ha : inRam a 1) (hf : free a.toNat)
    (hk : ∀ p, keep p → free p ∧ a.toNat ≠ p) :
    img.pool free ⊢@{IProp GF}
      a ↦ₕ [⟨0, 0, img.byte a.toNat⟩] ∗ img.pool keep := by
  unfold pool memCells
  iintro ⟨%m, Hm, %hm⟩
  icases (BigSepM.bigSepM_delete (hm a ha hf)).1 $$ Hm with ⟨Ha, Hm⟩
  iframe Ha
  iexists delete m a
  iframe Hm
  ipureintro
  intro b hb hb'
  obtain ⟨hf', hne⟩ := hk _ hb'
  have hn : a ≠ b := fun heq => hne (congrArg BitVec.toNat heq)
  rw [LawfulPartialMap.get?_delete_ne hn]
  exact hm b hb hf'

/-- All offsets in a RAM access are representable and stay in DRAM. -/
theorem ram_offset {a : PAddr} {n : Nat} (ha : inRam a n)
    (i : Nat) (hi : i < n) :
    inRam (a + BitVec.ofNat 64 i) 1 ∧
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  unfold inRam ramEnd at ha ⊢
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show a.toNat + i < 2^64 by omega)]
  omega

/-- A persistent record of a collection of bytes from the image.
The list may contain duplicates. -/
def frozen (img : BootImage) (xs : List PAddr) : IProp GF := iprop%
  [∗list] a ∈ xs, imgByte a (img.byte a.toNat)

instance (img : BootImage) (xs : List PAddr) :
    Persistent (PROP := IProp GF) (img.frozen xs) := by unfold frozen; infer_instance

theorem frozen_at (img : BootImage) {xs : List PAddr} {a : PAddr}
    (h : a ∈ xs) : img.frozen xs ⊢@{IProp GF} imgByte a (img.byte a.toNat) := by
  unfold frozen
  exact BigSepL.bigSepL_mem h

/-- The code evidence needs agreement only for addresses being frozen. -/
theorem frozen_agree (img target : BootImage) {xs : List PAddr}
    (h : ∀ a ∈ xs, img.byte a.toNat = target.byte a.toNat) :
    img.frozen xs ⊢@{IProp GF} target.frozen xs := by
  unfold frozen
  apply BigSepL.bigSepL_mono
  intro k a hk
  rw [h a (List.mem_of_getElem? hk)]

private theorem freeze_byte (img : BootImage) (a : PAddr) :
    a ↦ₕ [⟨0, 0, img.byte a.toNat⟩] ⊢@{IProp GF} |==> imgByte a (img.byte a.toNat) := by
  unfold imgByte
  iintro H
  imod pointsTo_persist $$ H with H
  imodintro
  iexists 0
  iexact H

/-- Each distinct byte is removed and made persistent once. Repeated
uses of the byte in the list are justified by persistence. -/
theorem pool_freeze (img : BootImage) {free keep : Nat → Prop} (xs : List PAddr)
    (hv : ∀ a ∈ xs, inRam a 1 ∧ free a.toNat)
    (hk : ∀ p, keep p → free p ∧ ∀ a ∈ xs, a.toNat ≠ p) :
    img.pool free ⊢@{IProp GF} |==> (img.frozen xs ∗ img.pool keep) := by
  induction xs generalizing free with
  | nil =>
    iintro H
    imodintro
    isplitr [H]
    · unfold frozen; exact BigSepL.bigSepL_nil_intro
    iapply pool_restrict img (fun p hp => (hk p hp).1) $$ H
  | cons a xs ih =>
    have htail := fun b hb => hv b (List.mem_cons_of_mem a (l := xs) hb)
    iintro H
    by_cases h : a ∈ xs
    · imod (ih htail (fun p hp => ⟨(hk p hp).1, fun b hb =>
        (hk p hp).2 b (List.mem_cons_of_mem a hb)⟩)) $$ H with ⟨#Hxs, H⟩
      imodintro
      iframe H
      unfold frozen
      iapply BigSepL.bigSepL_cons.2
      isplit
      · iapply BigSepL.bigSepL_mem h $$ Hxs
      · iexact Hxs
    · obtain ⟨ha, hf⟩ := hv a List.mem_cons_self
      let rest := fun p => free p ∧ a.toNat ≠ p
      icases (pool_take img (keep := rest) a ha hf (fun _ hp => hp)) $$ H with ⟨Ha, H⟩
      imod (freeze_byte img a) $$ Ha with Ha
      have hv' : ∀ b ∈ xs, inRam b 1 ∧ rest b.toNat := by
        intro b hb
        exact ⟨(htail b hb).1, (htail b hb).2, fun heq =>
          h ((BitVec.eq_of_toNat_eq heq).symm ▸ hb)⟩
      have hk' : ∀ p, keep p → rest p ∧ ∀ b ∈ xs, b.toNat ≠ p := by
        intro p hp
        obtain ⟨hf', hd⟩ := hk p hp
        exact ⟨⟨hf', hd _ List.mem_cons_self⟩, fun b hb => hd b (List.mem_cons_of_mem a hb)⟩
      imod (ih hv' hk') $$ H with ⟨Hxs, H⟩
      imodintro
      iframe H
      unfold frozen
      iapply BigSepL.bigSepL_cons.2
      iframe Ha Hxs

/-- The byte addresses of a little-endian word. -/
def window (a : PAddr) (n : Nat) : List PAddr :=
  (List.range n).map fun j => a + BitVec.ofNat 64 j

theorem mem_window {a b : PAddr} {n : Nat} (ha : inRam a n) :
    b ∈ window a n ↔ a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + n := by
  simp only [window, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [(ram_offset ha _ hi).2]
    omega
  · intro hb
    have hi : b.toNat - a.toNat < n := by omega
    refine ⟨_, hi, BitVec.eq_of_toNat_eq ?_⟩
    rw [(ram_offset ha _ hi).2]
    omega

/-- Decode any little-endian word whose bytes have been made persistent. -/
theorem frozen_word (img : BootImage) {xs : List PAddr}
    (a : PAddr) (n : Nat) (w : BitVec (8 * n))
    (hs : ∀ b ∈ window a n, b ∈ xs)
    (hv : ∀ j < n, img.byte (a + BitVec.ofNat 64 j).toNat = nthByte w j) :
    img.frozen xs ⊢@{IProp GF} imgBytes a n w := by
  unfold imgBytes
  letI : Intuitionistic (PROP := IProp GF) (img.frozen xs) := ⟨intuitionistic_alias⟩
  apply BigSepL.bigSepL_intro
  intro k j h
  have hj := List.mem_of_getElem? h
  rw [← hv j (List.mem_range.mp hj)]
  exact frozen_at img (hs _ (List.mem_map.mpr ⟨j, hj, rfl⟩))

/-- Take a byte sequence at a single context without packing it into
a machine word. The byte values are indexed from the start of the range. -/
theorem pool_bytes (img : BootImage) {free keep : Nat → Prop}
    (ξ : CtxId) (a : PAddr) (vs : Nat → BitVec 8) (n : Nat)
    (ha : inRam a n)
    (hv : ∀ j < n, img.byte (a + BitVec.ofNat 64 j).toNat = vs j)
    (hf : ∀ p, a.toNat ≤ p → p < a.toNat + n → free p)
    (hk : ∀ p, keep p → free p ∧ (p < a.toNat ∨ a.toNat + n ≤ p)) :
    img.pool free ⊢@{IProp GF}
      ([∗list] j ∈ List.range n, ctxByte ξ (a + BitVec.ofNat 64 j) (DFrac.own 1) (vs j)) ∗
      img.pool keep := by
  induction n generalizing free with
  | zero =>
    iintro H
    isplitr [H]
    · exact BigSepL.bigSepL_nil_intro
    iapply pool_restrict img (fun p hp => (hk p hp).1) $$ H
  | succ n ih =>
    let b := a + BitVec.ofNat 64 n
    obtain ⟨hb, hbn⟩ : inRam b 1 ∧ b.toNat = a.toNat + n := ram_offset ha _ (by omega)
    let rest := fun p => free p ∧ b.toNat ≠ p
    have htake := pool_take (GF := GF) img (free := free) (keep := rest) b hb
      (hf _ (by omega) (by omega)) (fun _ hp => hp)
    have ha' : inRam a n := ⟨ha.1, Nat.le_trans (by omega) ha.2⟩
    have hf' : ∀ p, a.toNat ≤ p → p < a.toNat + n → rest p := by
      intro p h1 h2
      exact ⟨hf p h1 (by omega), by omega⟩
    have hk' : ∀ p, keep p → rest p ∧ (p < a.toNat ∨ a.toNat + n ≤ p) := by
      intro p hp
      obtain ⟨h1, h2⟩ := hk p hp
      exact ⟨⟨h1, by omega⟩, by omega⟩
    have hrec := ih ha' (fun j hj => hv _ (by omega)) hf' hk'
    rw [List.range_succ]
    iintro H
    icases htake $$ H with ⟨Hb, H⟩
    icases hrec $$ H with ⟨Hxs, H⟩
    iframe H
    iapply BigSepL.bigSepL_snoc.2
    iframe Hxs
    rw [← hv n (by omega)]
    iapply histByte_img_ctx ξ b _ 0 _ $$ Hb

/-- Take a writable word. Its bytes remain tied to the original load
and timestamp zero, hence are justified in any context. -/
theorem pool_word (img : BootImage) {free keep : Nat → Prop}
    (ξ : CtxId) (a : PAddr) (n : Nat) (w : BitVec (8 * n))
    (ha : inRam a n)
    (hv : ∀ j < n, img.byte (a + BitVec.ofNat 64 j).toNat = nthByte w j)
    (hf : ∀ p, a.toNat ≤ p → p < a.toNat + n → free p)
    (hk : ∀ p, keep p → free p ∧ (p < a.toNat ∨ a.toNat + n ≤ p)) :
    img.pool free ⊢@{IProp GF} ctxBytes ξ a n (DFrac.own 1) w ∗ img.pool keep :=
  pool_bytes img ξ a (nthByte w) n ha hv hf hk

end MachCSL.BootImage
