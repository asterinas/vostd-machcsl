import MachCSL.InitMem
import M0.Code.Checks

/-! From initial ownership of the physical RAM histories to the concrete
code and mutable words used by the Iris handoff proof. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1000000

private theorem readLE_bound (f : Nat → BitVec 8) (p n : Nat) :
    readLE (fun x => (f x).toNat) p n < 2 ^ (8 * n) := by
  induction n generalizing p with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE, Nat.mul_succ, Nat.pow_add]
    have := ih (p + 1)
    have := (f p).isLt
    omega

private theorem readLE_shift (f : Nat → BitVec 8) (p n j : Nat) (hj : j < n) :
    readLE (fun x => (f x).toNat) p n / 2 ^ (8 * j) =
      readLE (fun x => (f x).toNat) (p + j) (n - j) := by
  induction j generalizing p n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [readLE, Nat.mul_succ, Nat.add_comm (8 * j), Nat.pow_add,
        ← Nat.div_div_eq_div_mul]
      let tail := readLE (fun x => (f x).toNat) (p + 1) n
      have he : ((f p).toNat + 256 * tail) / 2 ^ 8 = tail := by
        have := (f p).isLt
        omega
      rw [he, show p + (j + 1) = p + 1 + j by omega, Nat.succ_sub_succ]
      exact ih _ n (by omega)

/-- A little-endian ELF load recovers each of the original bytes.
This also covers zero-filled tails. -/
theorem readLE_byte (f : Nat → BitVec 8) (p n j : Nat) (hj : j < n) :
    f (p + j) = nthByte (BitVec.ofNat (8 * n) (readLE (fun x => (f x).toNat) p n)) j := by
  apply BitVec.eq_of_toNat_eq
  rw [nthByte, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (readLE_bound _ _ _), Nat.shiftRight_eq_div_pow, readLE_shift f p n j hj]
  have he : n - j = n - j - 1 + 1 := by omega
  rw [he, readLE]
  have := (f (p + j)).isLt
  omega

variable [platform : Board]

theorem Image.byte_of_readLE (img : Image) (a : PAddr) (n : Nat) (ha : inRam a n) :
    ∀ j < n, img.boot.byte (a + BitVec.ofNat 64 j).toNat =
      nthByte (BitVec.ofNat (8 * n) (readLE (fun x => (img.boot.byte x).toNat) a.toNat n)) j := by
  intro j hj
  rw [(BootImage.ram_offset ha _ hj).2]
  exact readLE_byte img.boot.byte _ n j hj

/-- Firmware, device tree, and unused RAM are not constrained by the
ELF loader. All bytes in PT_LOAD ranges, including zero-filled tails,
must agree with its interpretation of the image. -/
def Image.Loaded (img : Image) (real : BootImage) : Prop :=
  ∀ s ∈ img.segments, ∀ p, s.pa ≤ p → p < s.pa + s.memsz → real.byte p = img.boot.byte p

omit platform in
theorem Image.loaded_boot (img : Image) : img.Loaded img.boot :=
  fun _ _ _ _ _ => rfl

def Image.Agrees (img : Image) (real : BootImage) (a : PAddr) (n : Nat) : Prop :=
  ∀ p, a.toNat ≤ p → p < a.toNat + n → real.byte p = img.boot.byte p

omit platform in
theorem Image.Loaded.agrees {img : Image} {real : BootImage} (h : img.Loaded real)
    {a : PAddr} {n : Nat} {s : Segment} (hs : s ∈ img.segments)
    (lo : s.pa ≤ a.toNat) (hi : a.toNat + n ≤ s.pa + s.memsz) :
    img.Agrees real a n := by
  intro p hp hq
  exact h s hs p (by omega) (by omega)

theorem Image.Agrees.read_bytes {img : Image} {real : BootImage} {a : PAddr} {n : Nat}
    (h : img.Agrees real a n) (ha : inRam a n) :
    ∀ j < n, real.byte (a + BitVec.ofNat 64 j).toNat =
      nthByte (BitVec.ofNat (8 * n) (readLE (fun x => (img.boot.byte x).toNat) a.toNat n)) j := by
  intro j hj
  have := (BootImage.ram_offset ha j hj).2
  rw [h _ (by omega) (by omega)]
  exact img.byte_of_readLE _ _ ha j hj

/-- Addresses outside the specified collection of physical windows. -/
def outside (xs : List PAddr) (n p : Nat) : Prop :=
  ∀ a ∈ xs, p < a.toNat ∨ a.toNat + n ≤ p

def codeBytes (pcs : List PAddr) : List PAddr :=
  pcs.flatMap fun pc => BootImage.window pc 4

/-- Initial memory retained after providing all resources for the
prefix and the first instruction in the high mapping. -/
def bootSpare (p : Nat) : Prop := outside fetchPCs 4 p ∧ outside ownedWords 8 p

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem Image.freeze_code (img : Image) {real : BootImage} {free keep : Nat → Prop}
    (pcs : List PAddr) (hl : ∀ pc ∈ pcs, img.Agrees real pc 4)
    (hr : ∀ pc ∈ pcs, inRam pc 4)
    (hf : ∀ pc ∈ pcs, ∀ p, pc.toNat ≤ p → p < pc.toNat + 4 → free p)
    (hk : ∀ p, keep p → free p ∧ outside pcs 4 p) :
    real.pool free ⊢@{IProp GF} |==> (img.boot.frozen (codeBytes pcs) ∗ real.pool keep) := by
  have hv : ∀ a ∈ codeBytes pcs, inRam a 1 ∧ free a.toNat := by
    intro a ha
    obtain ⟨pc, hpc, hin⟩ := List.mem_flatMap.mp ha
    have hram := hr pc hpc
    obtain ⟨h1, h2⟩ := (BootImage.mem_window hram).mp hin
    exact ⟨by unfold inRam at hram ⊢; omega, hf pc hpc _ h1 h2⟩
  have hk' : ∀ p, keep p → free p ∧ ∀ a ∈ codeBytes pcs, a.toNat ≠ p := by
    intro p hp
    obtain ⟨hf', hd⟩ := hk p hp
    refine ⟨hf', ?_⟩
    intro a ha
    obtain ⟨pc, hpc, hin⟩ := List.mem_flatMap.mp ha
    obtain ⟨h1, h2⟩ := (BootImage.mem_window (hr pc hpc)).mp hin
    have := hd pc hpc
    omega
  have hagree : ∀ a ∈ codeBytes pcs, real.byte a.toNat = img.boot.byte a.toNat := by
    intro a ha
    obtain ⟨pc, hpc, hin⟩ := List.mem_flatMap.mp ha
    obtain ⟨h1, h2⟩ := (BootImage.mem_window (hr pc hpc)).mp hin
    exact hl pc hpc _ h1 h2
  iintro H
  imod (real.pool_freeze _ hv hk') $$ H with ⟨Hxs, H⟩
  imodintro
  iframe H
  iapply real.frozen_agree img.boot hagree $$ Hxs

theorem Image.code_at (img : Image) {pcs : List PAddr} {pc : PAddr}
    (hr : inRam pc 4) (hpc : pc ∈ pcs) :
    img.boot.frozen (codeBytes pcs) ⊢@{IProp GF} imgBytes pc 4 (img.word pc.toNat) := by
  apply BootImage.frozen_word
  · intro a ha
    exact List.mem_flatMap.mpr ⟨pc, hpc, ha⟩
  · exact img.byte_of_readLE pc 4 hr

private theorem Image.initial_ram {img : Image} {a : PAddr} {n : Nat}
    {w : BitVec (8 * n)} (hn : 0 < n ∧ n ≤ 8) (h : img.initialBytes a n w = true) :
    inRam a n := by
  simp only [Image.initialBytes, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have lo : inRam a 1 := by simpa using (h 0 (List.mem_range.mpr hn.1)).1
  have hi := (h (n-1) (List.mem_range.mpr (by omega))).1
  have hmax : ramEnd ≤ 2^56 := platform.compatible.physical
  unfold inRam at lo hi ⊢
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hi
  omega

private theorem Image.bare_windows (img : Image) {pcs : List PAddr} (pc : PAddr) (xs : List Bare.Row)
    (hr : ∀ a ∈ pcs, inRam a 4) (hs : ∀ a ∈ barePCs pc xs, a ∈ pcs) :
    img.boot.frozen (codeBytes pcs) ⊢@{IProp GF} Bare.text img pc xs := by
  induction xs generalizing pc with
  | nil =>
    rw [Bare.text]
    iintro _
    iempintro
  | cons i xs ih =>
    rw [Bare.text]
    rw [barePCs] at hs
    have h := hs pc List.mem_cons_self
    iintro #H
    isplit
    · iapply img.code_at (hr pc h) h $$ H
    · iapply ih (i.npc pc) (fun a ha => hs a (List.mem_cons_of_mem pc ha)) $$ H

private theorem Image.switch_windows (img : Image) {pcs : List PAddr} (xs : Switch.Code)
    (hr : ∀ a ∈ pcs, inRam a 4) (hs : ∀ a ∈ xs.map Prod.fst, a ∈ pcs) :
    img.boot.frozen (codeBytes pcs) ⊢@{IProp GF} Switch.windows img xs := by
  induction xs with
  | nil =>
    rw [Switch.windows, MachCSL.Binary.windows]
    iintro _
    iempintro
  | cons x xs ih =>
    obtain ⟨pc, i⟩ := x
    rw [Switch.windows, MachCSL.Binary.windows]
    rw [List.map_cons] at hs
    have h := hs pc List.mem_cons_self
    iintro #H
    isplit
    · iapply img.code_at (hr pc h) h $$ H
    · iapply ih (fun a ha => hs a (List.mem_cons_of_mem pc ha)) $$ H

variable [CurCtx]

/-- Take the initial physical doublewords used by a list of stores.
Pairwise disjoint windows are needed here, unlike the code case. -/
theorem Image.pool_cells (img : Image) {real : BootImage} {free keep : Nat → Prop} (xs : Stores)
    (hl : ∀ a ∈ xs.map Prod.fst, img.Agrees real a 8)
    (hr : ∀ a ∈ xs.map Prod.fst, inRam a 8)
    (hd : (xs.map Prod.fst).Pairwise (fun a b => apart a 8 b 8))
    (hf : ∀ a ∈ xs.map Prod.fst, ∀ p, a.toNat ≤ p → p < a.toNat + 8 → free p)
    (hk : ∀ p, keep p → free p ∧ outside (xs.map Prod.fst) 8 p) :
    real.pool free ⊢@{IProp GF} Bare.cells (Bare.before img) xs ∗ real.pool keep := by
  induction xs generalizing free with
  | nil =>
    rw [Bare.cells]
    iintro H
    isplitr [H]
    · iempintro
    iapply real.pool_restrict (fun p hp => (hk p hp).1) $$ H
  | cons x xs ih =>
    obtain ⟨a, w⟩ := x
    simp only [List.map_cons] at hl hr hd hf hk
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hd
    let rest := fun p => free p ∧ (p < a.toNat ∨ a.toNat + 8 ≤ p)
    have hram := hr a List.mem_cons_self
    have hw := real.pool_word (GF := GF) (keep := rest) curCtx a 8 (img.pte [] a)
      hram ((hl a List.mem_cons_self).read_bytes hram) (hf a List.mem_cons_self) (fun _ hp => hp)
    have hf' : ∀ b ∈ xs.map Prod.fst, ∀ p, b.toNat ≤ p → p < b.toNat + 8 → rest p := by
      intro b hb p h1 h2
      have h := ha b hb
      unfold apart at h
      exact ⟨hf b (List.mem_cons_of_mem a hb) p h1 h2, by omega⟩
    have hk' : ∀ p, keep p → rest p ∧ outside (xs.map Prod.fst) 8 p := by
      intro p hp
      obtain ⟨hf'', hd'⟩ := hk p hp
      exact ⟨⟨hf'', hd' _ List.mem_cons_self⟩, fun b hb => hd' b (List.mem_cons_of_mem a hb)⟩
    have hrec := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      (fun b hb => hr b (List.mem_cons_of_mem a hb)) ht hf' hk'
    rw [Bare.cells]
    iintro H
    icases hw $$ H with ⟨Hw, H⟩
    icases hrec $$ H with ⟨Hxs, H⟩
    iframe H Hxs
    unfold Bare.before
    iexact Hw

/-- The instruction windows and all six mutable doublewords can be
obtained together from the loaded histories. Every other RAM byte is
still available for the continuation, including the BSS and the stack.
The register file at the SBI handoff is a separate obligation. -/
private theorem Image.init_bootMemory_of_agree (img : Image) (h : img.layoutOK = true)
    {real : BootImage} (hlt : ∀ pc ∈ fetchPCs, img.Agrees real pc 4)
    (hlw : ∀ a ∈ ownedWords, img.Agrees real a 8)
    (σ : MState) (hb : bootFacts real σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      |==> (img.bootMemory ∗ real.pool bootSpare) := by
  simp only [layoutOK, Bool.and_eq_true, List.all_eq_true] at h
  have hr : ∀ pc ∈ fetchPCs, inRam pc 4 := fun pc hp =>
    Image.initial_ram (by decide) (h.1 pc hp).1
  have hw : ∀ a ∈ ownedWords, inRam a 8 := fun a ha =>
    Image.initial_ram (by decide) (h.2 a ha).1.1
  have hf : ∀ a ∈ ownedWords, ∀ p, a.toNat ≤ p → p < a.toNat + 8 → outside fetchPCs 4 p := by
    intro a ha p h1 h2 pc hp
    have hd := separated.2 a ha pc hp
    unfold apart at hd
    omega
  have hbare := img.bare_windows (GF := GF) Bare.entryPC Bare.prefixRows hr (by
    intro a ha
    exact List.mem_append_left _ (List.mem_append_left _ ha))
  have hs := img.switch_windows (GF := GF) Switch.rows hr (by
    intro a ha
    exact List.mem_append_left _ (List.mem_append_right _ ha))
  have hp : highPA ∈ fetchPCs := List.mem_append_right _ List.mem_cons_self
  have hhigh := img.code_at (GF := GF) (hr highPA hp) hp
  have hcode := img.freeze_code (GF := GF) (free := fun _ => True)
    (keep := outside fetchPCs 4) fetchPCs hlt hr (fun _ _ _ _ _ => trivial)
    (fun _ hp => ⟨trivial, hp⟩)
  have hcells := img.pool_cells (GF := GF) (free := outside fetchPCs 4) (keep := bootSpare)
    ((KA.rootPageTable, 0) :: bootStores) hlw hw separated.1 hf (fun _ hp => hp)
  rw [Bare.cells] at hcells
  simp only [Bare.before] at hcells
  unfold Image.bootMemory
  iintro Hm
  icases real.pool_init σ hb $$ Hm with H
  imod hcode $$ H with ⟨#Hcode, H⟩
  icases hcells $$ H with ⟨⟨Hlow, Hcells⟩, H⟩
  imodintro
  iframe H Hcells
  isplitr [Hlow]
  · iapply hbare $$ Hcode
  isplitr [Hlow]
  · iapply hs $$ Hcode
  isplitr [Hlow]
  · iapply hhigh $$ Hcode
  iexact Hlow

/-- The standalone kernel load with no external firmware data. -/
theorem Image.init_bootMemory (img : Image) (h : img.layoutOK = true)
    (σ : MState) (hb : bootFacts img.boot σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      |==> (img.bootMemory ∗ img.boot.pool bootSpare) :=
  img.init_bootMemory_of_agree h (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) σ hb

/-- An ELF-backed initial image with arbitrary contents away from the
loadable segments. In particular this permits a real firmware DTB. -/
theorem Image.init_bootMemory_loaded (img : Image) (h : img.layoutOK = true)
    (hsizes : ∀ s ∈ img.segments, s.filesz ≤ s.memsz)
    {real : BootImage} (hl : img.Loaded real) (σ : MState) (hb : bootFacts real σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      |==> (img.bootMemory ∗ real.pool bootSpare) := by
  refine img.init_bootMemory_of_agree h ?_ ?_ σ hb
  all_goals
    simp only [layoutOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at h
  · intro pc hp
    obtain ⟨s, hs, ⟨_, lo⟩, hi⟩ := (h.1 pc hp).2
    have := hsizes s hs
    exact hl.agrees hs lo (by omega)
  · intro a ha
    obtain ⟨s, hs, ⟨⟨_, lo⟩, hi⟩, _⟩ := (h.2 a ha).2
    exact hl.agrees hs lo hi

end M0
