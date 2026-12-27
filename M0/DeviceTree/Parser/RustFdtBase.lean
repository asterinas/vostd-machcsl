import M0.Boot.RustCall
import MachCSL.WpSmodeFrame12b

/-! Firmware data and the result area of `Fdt::from_ptr`. The loader
places the ELF in RAM, while the DTB bytes are supplied by the firmware.
The header is read through the 512 GiB linear mapping. Code and stack
continue to use the kernel image mapping. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Header := Nat → BitVec 8
abbrev Words := Nat → BitVec 32

/-- Big-endian words in the fixed-size flattened device tree header. -/
def word (h : Header) (i : Nat) : BitVec 32 :=
  h (4 * i) ++ h (4 * i + 1) ++ h (4 * i + 2) ++ h (4 * i + 3)

/-- These are the header tests performed by the compiled constructor.
They impose no validity condition on the tree or on block offsets. -/
structure Accepts (h : Header) : Prop where
  magic : word h 0 = 0xd00dfeed
  size : 40 ≤ (word h 1).toNat

instance (h : Header) : Decidable (Accepts h) :=
  decidable_of_iff (word h 0 = 0xd00dfeed ∧ 40 ≤ (word h 1).toNat)
    ⟨fun p => ⟨p.1, p.2⟩, fun p => ⟨p.magic, p.size⟩⟩

def bytePA (blob : Addr) (i : Nat) : Addr := blob + BitVec.ofNat 64 i
def fieldPA (i : Nat) : Addr := (KA.stackTop - 0x30) + BitVec.ofNat 64 (4 * i)

variable [platform : Board]

/-- The constructor needs the first 40 bytes within RAM and within the
single 512 GiB Sv48 linear leaf installed during bootstrap. -/
structure Reachable (blob : Addr) : Prop where
  ram : inRam blob 40
  mapped : blob.toNat + 40 ≤ 2^39

omit platform in
theorem linearVA_ne_zero {blob : Addr} (h : blob.toNat + 40 ≤ 2^39) :
    linearVA blob ≠ 0#64 := by
  intro he
  have := congrArg BitVec.toNat he
  simp [linearVA] at this
  omega

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def headerAt (blob : Addr) (h : Header) : IProp GF := iprop%
  [∗list] i ∈ List.range 40, bytePA blob i ↦ₘ h i

abbrev headerBytes := headerAt (GF := GF) dtb

def spills (s0 s1 : Addr) : IProp GF := iprop%
  bytesPointsTo (KA.stackTop - 0x88) 8 (DFrac.own 1) s0 ∗ bytesPointsTo (KA.stackTop - 0x90) 8 (DFrac.own 1) s1

def fields (w : Words) : IProp GF := iprop%
  [∗list] i ∈ List.range 10, bytesPointsTo (fieldPA i) 4 (DFrac.own 1) (w i)

def result (ptr len : Addr) (w : Words) : IProp GF := iprop%
  bytesPointsTo (KA.stackTop - 0x40) 8 (DFrac.own 1) ptr ∗
  bytesPointsTo (KA.stackTop - 0x38) 8 (DFrac.own 1) len ∗ fields w

/-- Each header byte is borrowed from the same contiguous 40-byte buffer. -/
theorem header_access (blob : Addr) (h : Header) (i : Nat) (hi : i < 40) (F : IProp GF) :
    headerAt blob h ∗ F ⊢ bytesPointsTo (bytePA blob i) 1 (DFrac.own 1) (h i) ∗
      (bytesPointsTo (bytePA blob i) 1 (DFrac.own 1) (h i) -∗ headerAt blob h ∗ F) := by
  have x : nthByte (n := 1) (h i) 0 = h i := by
    simp [nthByte]
  unfold bytesPointsTo ctxBytes headerAt
  simp only [show List.range 1 = [0] by rfl, Iris.Algebra.BigOpL.bigOpL_cons,
    Iris.Algebra.BigOpL.bigOpL_nil, BitVec.add_zero, x]
  iintro ⟨Hs, HF⟩
  icases BigSepL.bigSepL_mem_acc (Φ := fun j => iprop(bytePA blob j ↦ₘ h j))
    (List.mem_range.mpr hi) $$ Hs with ⟨Hb, Hret⟩
  iframe Hb
  iintro ⟨Hb, _⟩
  iframe HF
  iapply Hret $$ Hb

/-- Replace one indexed field, keeping every other field. -/
theorem fields_access (w w' : Words) (i : Nat) (hi : i < 10)
    (hrest : ∀ j, j < 10 → j ≠ i → w j = w' j) :
    fields (GF := GF) w ⊢ bytesPointsTo (fieldPA i) 4 (DFrac.own 1) (w i) ∗
      (bytesPointsTo (fieldPA i) 4 (DFrac.own 1) (w' i) -∗ fields w') := by
  let Φ := fun (f : Words) (_ j : Nat) => bytesPointsTo (GF := GF) (fieldPA j) 4 (DFrac.own 1) (f j)
  have hi' : (List.range 10)[i]? = some i := by simp [hi]
  have hs := (BigSepL.bigSepL_delete_cond (Φ := Φ w) hi').1
  have ht := (BigSepL.bigSepL_delete_cond (Φ := Φ w') hi').2
  unfold fields
  iintro H
  icases hs $$ H with ⟨Hfield, Hothers⟩
  iframe Hfield
  iintro Hfield
  iapply ht
  iframe Hfield
  iapply (show ([∗list] k ↦ j ∈ List.range 10, if k = i then emp else Φ w k j) ⊢
      [∗list] k ↦ j ∈ List.range 10, if k = i then emp else Φ w' k j by
    apply BigSepL.bigSepL_mono
    intro k j hj
    obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [List.length_range] at hk
    simp only [List.getElem_range] at he
    subst j
    by_cases he : k = i
    · simp only [he, ↓reduceIte]; exact .rfl
    simp only [Φ, hrest k hk he]
    exact .rfl)
  iexact Hothers

/-- Translation obligations are kept separate so the instruction proof
can be reused independently of the implementation of TLB invariants. -/
structure Linear (cpu : CPU) (c : MConf) (blob : Addr) : Prop where
  ram : inRam blob 40
  read : ∀ i : Nat, i < 40 →
    transSpecA cpu c (T (GF := GF) cpu) (linearVA blob + BitVec.signExtend 64 (BitVec.ofNat 12 i))
      (.Load .Data) (bytePA blob i)

theorem linear [BootWindow] (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {blob : Addr} (hblob : Reachable blob) : Linear (GF := GF) cpu c blob := by
  refine ⟨hblob.ram, ?_⟩
  intro i hi
  refine translateLinear cpu hc _ _ _ (Or.inr (Or.inl rfl)) ?_
  have h : BitVec.signExtend 64 (BitVec.ofNat 12 i) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
    simp
    split <;> omega
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · have := hblob.mapped
    simp [linearVA]; omega
  · have := hblob.mapped
    simp [linearVA]; omega
  · apply BitVec.eq_of_toNat_eq
    have := hblob.mapped
    simp [physLinear, linearVA, bytePA]
    omega

def loadValue (unsigned : Bool) (b : BitVec 8) : Addr :=
  if unsigned then BitVec.setWidth 64 b else BitVec.signExtend 64 b

theorem readByte [TorRam] {blob : Addr} (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c) (hl : Linear (GF := GF) cpu c blob)
    (pc npc : Addr) (d : Reg) (hd : d ≠ 0#5) (r : RegMap) (ha : r.get 11 = linearVA blob)
    (h : Header) (F : IProp GF) (unsigned : Bool) (i : Nat)
    (hi : i < 40) :
    execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.LOAD (BitVec.ofNat 12 i, .Regidx 11, .Regidx d, unsigned, 1)) pc npc npc
      iprop(T cpu ∗ gprFile cpu r ∗ headerAt blob h ∗ F)
      iprop(T cpu ∗ gprFile cpu (r.set d (loadValue unsigned (h i))) ∗ headerAt blob h ∗ F) := by
  have hram := bootRam_valid.subrange hl.ram i 1 hi hi
  cases unsigned
  · exact (execSpecF_lbMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
      pc npc (BitVec.ofNat 12 i) d 11 hd r (bytePA blob i) (DFrac.own 1) (h i) hram
      (by rw [ha]; exact hl.read i hi)).memAccess (header_access blob h i hi F)
  · exact (execSpecF_lbuMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
      pc npc (BitVec.ofNat 12 i) d 11 hd r (bytePA blob i) (DFrac.own 1) (h i) hram
      (by rw [ha]; exact hl.read i hi)).memAccess (header_access blob h i hi F)

end M0.Rust.Fdt
