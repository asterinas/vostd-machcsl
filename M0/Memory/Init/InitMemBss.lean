import M0.Memory.Init.InitMem
import M0.Boot.Paging.BssRows

/-! Reserve the virtual boot routine, physical BSS, and the linear
mapping needed by the first device-tree access. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2000000

/-- Physical code addresses for a path in the high mapping. -/
def Mapped.pcs (rows : Switch.Code) : List PAddr := rows.map fun x => Mapped.phys x.1

/-- Require each fetch window to be in the executable, file-backed
portion of a load segment, as well as within physical RAM. -/
def Image.codeLayout [platform : Board] (img : Image) (rows : Switch.Code) : Bool :=
  (Mapped.pcs rows).all fun pc =>
    decide (inRam pc 4) && img.segments.any fun s =>
      (s.flags &&& 1) == 1 && s.pa ≤ pc.toNat &&
        pc.toNat + 4 ≤ s.pa + s.filesz && pc.toNat + 4 ≤ s.pa + s.memsz

/-- Readable load segment, with write permission where it is needed. -/
def Image.dataLayout (img : Image) (a : PAddr) (n : Nat) (write : Bool) : Bool :=
  img.segments.any fun s =>
    (s.flags &&& 4) == 4 && (!write || (s.flags &&& 2) == 2) &&
    s.pa ≤ a.toNat && a.toNat + n ≤ s.pa + s.memsz

theorem Image.Loaded.data {img : Image} {real : BootImage} (hl : img.Loaded real)
    {a : PAddr} {n : Nat} {write : Bool} (h : img.dataLayout a n write = true) :
    img.Agrees real a n := by
  simp only [Image.dataLayout, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨s, hs, ⟨_, lo⟩, hi⟩ := h
  exact hl.agrees hs lo hi

/-- The linker gives this BSS its own writable PT_LOAD. Also check
that no file-backed portion of any load segment intersects the range. -/
def Image.bssLayoutOK [platform : Board] (img : Image) : Bool :=
  (img.segments.all fun s => decide (s.filesz ≤ s.memsz)) &&
  img.codeLayout Bss.rows && img.dataLayout (KA.rootPageTable + 0x800) 8 false &&
  (img.segments.any fun s => (s.flags &&& 2) == 2 && s.pa == Bss.startPA.toNat &&
    s.filesz == 0 && s.memsz == Bss.size) &&
  (img.segments.all fun s =>
    decide (s.pa + s.filesz ≤ Bss.startPA.toNat ∨ Bss.startPA.toNat + Bss.size ≤ s.pa))

theorem Image.bss_zero [platform : Board] (img : Image) (h : img.bssLayoutOK = true)
    (p : Nat) (lo : Bss.startPA.toNat ≤ p) (hi : p < Bss.startPA.toNat + Bss.size) :
    img.boot.byte p = 0 := by
  simp only [Image.bssLayoutOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  cases he : img.segments.find? (·.contains p) with
  | none => simp [MachCSL.Binary.Image.boot, he]
  | some s =>
    have hs := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [MachCSL.Binary.Segment.contains, Bool.and_eq_true, decide_eq_true_eq] at hp
    have := h.2 s hs
    exact img.zero_fill s p he (by omega)

theorem Image.Loaded.bss [platform : Board] {img : Image} {real : BootImage} (hl : img.Loaded real)
    (h : img.bssLayoutOK = true) : img.Agrees real Bss.startPA Bss.size := by
  simp only [Image.bssLayoutOK, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, ⟨⟨_, hpa⟩, _⟩, hn⟩ := h.1.2
  exact hl.agrees hs (by omega) (by omega)

/-- A physical allocation can use only bytes that are still free. -/
def available (free : Nat → Prop) (a : PAddr) (n : Nat) : Prop :=
  ∀ p, a.toNat ≤ p → p < a.toNat + n → free p

def afterRange (free : Nat → Prop) (a : PAddr) (n p : Nat) : Prop :=
  free p ∧ (p < a.toNat ∨ a.toNat + n ≤ p)

def afterRows (free : Nat → Prop) (rows : Switch.Code) (p : Nat) : Prop :=
  free p ∧ outside (Mapped.pcs rows) 4 p

def avoids (xs : List PAddr) (n : Nat) (a : PAddr) (m : Nat) : Bool :=
  xs.all fun b => decide (apart b n a m)

theorem avoids_outside {xs : List PAddr} {n : Nat} {a : PAddr} {m : Nat}
    (h : avoids xs n a m = true) : available (outside xs n) a m := by
  simp only [avoids, List.all_eq_true, decide_eq_true_eq, apart] at h
  intro p lo hi b hb
  have := h b hb
  omega

def bootAvailable (a : PAddr) (n : Nat) : Bool :=
  avoids fetchPCs 4 a n && avoids ownedWords 8 a n

theorem available_boot {a : PAddr} {n : Nat} (h : bootAvailable a n = true) :
    available bootSpare a n := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  exact fun p lo hi => ⟨avoids_outside h1 p lo hi, avoids_outside h2 p lo hi⟩

theorem available.after_range {free : Nat → Prop} {a b : PAddr} {n m : Nat}
    (h : available free a n) (hd : apart b m a n) :
    available (afterRange free b m) a n := by
  intro p lo hi
  unfold apart at hd
  exact ⟨h p lo hi, by omega⟩

theorem available.after_rows {free : Nat → Prop} {a : PAddr} {n : Nat} {rows : Switch.Code}
    (h : available free a n) (hd : avoids (Mapped.pcs rows) 4 a n = true) :
    available (afterRows free rows) a n :=
  fun p lo hi => ⟨h p lo hi, avoids_outside hd p lo hi⟩

variable [platform : Board]
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem Image.mapped_windows (img : Image) {pcs : List PAddr} (rows : Switch.Code)
    (hr : ∀ a ∈ pcs, inRam a 4) (hs : ∀ a ∈ Mapped.pcs rows, a ∈ pcs) :
    img.boot.frozen (codeBytes pcs) ⊢@{IProp GF} Mapped.windows img rows := by
  induction rows with
  | nil =>
    rw [Mapped.windows, MachCSL.Binary.windows]
    iintro _
    iempintro
  | cons x xs ih =>
    obtain ⟨pc, i⟩ := x
    rw [Mapped.windows, MachCSL.Binary.windows]
    simp only [Mapped.pcs, List.map_cons] at hs
    have h := hs _ List.mem_cons_self
    iintro #H
    isplit
    · iapply img.code_at (hr _ h) h $$ H
    · iapply ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) $$ H

theorem Image.pool_mapped (img : Image) {real : BootImage} (hl : img.Loaded real)
    {free : Nat → Prop} (rows : Switch.Code) (h : img.codeLayout rows = true)
    (hf : ∀ pc ∈ Mapped.pcs rows, available free pc 4) :
    real.pool free ⊢@{IProp GF}
      |==> (Mapped.windows img rows ∗ real.pool (afterRows free rows)) := by
  simp only [codeLayout, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have hr := fun a ha => (h a ha).1
  have hagree : ∀ pc ∈ Mapped.pcs rows, img.Agrees real pc 4 := by
    intro pc hp
    obtain ⟨s, hs, ⟨⟨_, lo⟩, _⟩, hi⟩ := (h pc hp).2
    exact hl.agrees hs lo hi
  have freeze := img.freeze_code (GF := GF) (keep := afterRows free rows) _ hagree hr hf
    (fun _ hp => hp)
  iintro H
  imod freeze $$ H with ⟨Hw, H⟩
  imodintro
  iframe H
  iapply img.mapped_windows rows hr (fun _ hp => hp) $$ Hw

/-- Override the DTB reservation without changing the kernel's load
segments. The supplied byte function is indexed from the DTB start. -/
def Image.withDtb (img : Image) (data : Nat → BitVec 8) : BootImage where
  byte p := if p < dtb.toNat then img.boot.byte p else data (p - dtb.toNat)

omit platform in
theorem Image.withDtb_loaded (img : Image) (h : img.fits = true) (data : Nat → BitVec 8) :
    img.Loaded (img.withDtb data) := by
  simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro s hs p _ hp
  have : s.pa + s.memsz ≤ dtb.toNat := (h s hs).2
  exact ite_eq_left (by omega)

omit platform in
theorem Image.withDtb_byte (img : Image) (data : Nat → BitVec 8) (i : Nat) :
    (img.withDtb data).byte (dtb.toNat + i) = data i := by
  simp [Image.withDtb, show ¬ dtb.toNat + i < dtb.toNat by omega]

/-- Build byte-by-byte ownership directly from the exclusive pool.
The proof is structural in the length, without enumerating the BSS. -/
theorem Image.pool_region [CurCtx] (img : Image) {real : BootImage} {free : Nat → Prop}
    (a : PAddr) (n : Nat) (hl : img.Agrees real a n)
    (ha : inRam a n) (hf : available free a n) :
    real.pool free ⊢@{IProp GF}
      Bss.region a img.boot.byte n ∗ real.pool (afterRange free a n) := by
  induction n generalizing a free with
  | zero =>
    rw [Bss.region]
    iintro H
    isplitr [H]
    · iempintro
    iapply real.pool_restrict (fun _ hp => hp.1) $$ H
  | succ n ih =>
    have hr : inRam a 1 := ⟨ha.1, Nat.le_trans (by omega) ha.2⟩
    have hv : ∀ j < 1, real.byte (a + BitVec.ofNat 64 j).toNat =
        nthByte (n := 1) (img.boot.byte a.toNat) j := by
      intro j hj
      have hj' : j = 0 := by omega
      subst j
      simp only [BitVec.add_zero]
      rw [hl _ (by omega) (by omega)]
      apply BitVec.eq_of_toNat_eq
      simp [nthByte]
    have hs := real.pool_word (GF := GF) (free := free) (keep := afterRange free a 1)
      curCtx a 1 (img.boot.byte a.toNat) hr hv (fun p lo hi => hf p lo (by omega))
      (fun _ hp => hp)
    have he : (a + 1).toNat = a.toNat + 1 := by
      have hmax : ramEnd < 2^64 := ramLimit_lt
      unfold inRam at ha
      simp only [BitVec.toNat_add, show (1 : PAddr).toNat = 1 by rfl]
      omega
    have hr' : inRam (a + 1) n := by unfold inRam at ha ⊢; omega
    have hl' : img.Agrees real (a + 1) n :=
      fun p lo hi => hl p (by omega) (by omega)
    have hf' : available (afterRange free a 1) (a + 1) n :=
      fun p lo hi => ⟨hf p (by omega) (by omega), by omega⟩
    have hrest : ∀ p, afterRange free a (n + 1) p →
        afterRange (afterRange free a 1) (a + 1) n p := by
      rintro p ⟨hp, hd⟩
      exact ⟨⟨hp, by omega⟩, by omega⟩
    have hrec := ih _ hl' hr' hf'
    rw [Bss.region]
    iintro H
    icases hs $$ H with ⟨Ha, H⟩
    icases hrec $$ H with ⟨Htail, H⟩
    iframe Ha Htail
    iapply real.pool_restrict hrest $$ H

section
omit platform

/-- Every RAM byte other than the prefix resources, the remaining
boot assembly, the BSS, and the linear-map root entry. -/
def bssSpare : Nat → Prop :=
  afterRange (afterRange (afterRows bootSpare Bss.rows) Bss.startPA Bss.size) (KA.rootPageTable + 0x800) 8

def bssAvailable (a : PAddr) (n : Nat) : Bool :=
  bootAvailable a n && avoids (Mapped.pcs Bss.rows) 4 a n &&
  decide (apart Bss.startPA Bss.size a n) && decide (apart (KA.rootPageTable + 0x800) 8 a n)

theorem available_bss {a : PAddr} {n : Nat} (h : bssAvailable a n = true) :
    available bssSpare a n := by
  simp only [bssAvailable, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  exact (((available_boot h1).after_rows h2).after_range h3).after_range h4

private theorem bss_code_free :
    ∀ pc ∈ Mapped.pcs Bss.rows, available bootSpare pc 4 := by
  have h : (Mapped.pcs Bss.rows).all (fun a => bootAvailable a 4) = true := by decide +kernel
  exact fun pc hp => available_boot (List.all_eq_true.mp h pc hp)

private theorem bss_data_free :
    available (afterRows bootSpare Bss.rows) Bss.startPA Bss.size :=
  (available_boot (by decide +kernel)).after_rows (by decide +kernel)

private theorem bss_linear_free :
    available (afterRange (afterRows bootSpare Bss.rows) Bss.startPA Bss.size) (KA.rootPageTable + 0x800) 8 :=
  ((available_boot (by decide +kernel)).after_rows (by decide +kernel)).after_range (by decide +kernel)

end

/-- The full initial memory obligation for the path to Rust. This does
not require the DTB reservation to be empty. All bytes outside the
claimed ranges retain their actual contents, including firmware data. -/
theorem Image.init_bssMemory [BootWindow] [CurCtx] (img : Image) (h : img.layoutOK = true)
    (hbss : img.bssLayoutOK = true) (hlinear : img.pte [] (KA.rootPageTable + 0x800) = bootLeaf 0)
    {real : BootImage} (hl : img.Loaded real) (σ : MState) (hb : bootFacts real σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      |==> (img.bootMemory ∗ Mapped.windows img Bss.rows ∗
        Bss.region Bss.startPA img.boot.byte Bss.size ∗
        bytesPointsTo (KA.rootPageTable + 0x800) 8 (DFrac.own 1) (bootLeaf 0) ∗ real.pool bssSpare) := by
  have hdata := img.pool_region (GF := GF) _ _ (hl.bss hbss)
    (BootWindow.ram (by decide +kernel)) bss_data_free
  simp only [Image.bssLayoutOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbss
  obtain ⟨⟨⟨⟨hsizes, hc⟩, hpte⟩, _⟩, _⟩ := hbss
  have hinit := img.init_bootMemory_loaded (GF := GF) h hsizes hl σ hb
  have hcode := img.pool_mapped (GF := GF) hl Bss.rows hc bss_code_free
  have hram : inRam (KA.rootPageTable + 0x800) 8 := BootWindow.ram (by decide +kernel)
  have hleaf := real.pool_word (GF := GF) (keep := bssSpare) curCtx (KA.rootPageTable + 0x800) 8
    (img.pte [] (KA.rootPageTable + 0x800)) hram ((hl.data hpte).read_bytes hram) bss_linear_free
    (fun _ hp => hp)
  rw [hlinear] at hleaf
  iintro H
  imod hinit $$ H with ⟨Hboot, H⟩
  imod hcode $$ H with ⟨Hcode, H⟩
  icases hdata $$ H with ⟨Hbss, H⟩
  icases hleaf $$ H with ⟨Hleaf, H⟩
  imodintro
  iframe Hboot Hcode Hbss H Hleaf

end M0
