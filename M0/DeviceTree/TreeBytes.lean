import M0.DeviceTree.Tree

/-! Resources for the next parser. Reassemble the FDT header and the
unread file bytes without claiming the padding after the file. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def afterBlob (r : FreeRAM) (base : PAddr) (n : Nat) :=
  (afterTree r base).takeRange (base + 40) (n - 40)

def fileBytes (base : PAddr) (file : File) : IProp GF := iprop%
  [∗list] j ∈ List.range file.size, (base + BitVec.ofNat 64 j) ↦ₘ Dtb.byte file j

theorem recoverDtb {r : FreeRAM} (mem : ParserMemory r) {img : Image} (hc : Parser img)
    (fits : img.fits i.config = true) (firmware : BootImage) :
    let real := i.initial img firmware
    Rust.Fdt.headerAt (GF := GF) pa (Dtb.byte dt) ∗ real.pool (afterTree r pa).free ⊢
      fileBytes pa dt ∗ real.pool (afterBlob r pa dt.size).free := by
  have len : 40 ≤ dt.size := i.supported.valid.header
  have within : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at within
  have top : pa.toNat + dt.size < 2^64 := Nat.lt_of_le_of_lt within.2 i.supported.valid.top
  have base : (pa + 40).toNat = pa.toNat + 40 := by simp; omega
  have ram : inRam (pa + 40) (dt.size - 40) := by
    have orig : inRam pa dt.size := i.dtb_ram
    unfold inRam at *
    rw [base]
    omega
  have free : (afterTree r pa).allows (pa + 40) (dt.size - 40) = true := by
    refine (Bool.and_eq_true _ _).mpr ⟨mem.free _ _ ?_, decide_eq_true (Or.inl (Nat.le_of_eq base.symm))⟩
    rw [base]
    exact Nat.le_trans (i.afterBssEnd hc fits) (Nat.le_add_right _ _)
  have bytes := (i.initial img firmware).pool_bytes (GF := GF)
    (keep := (afterBlob r pa dt.size).free) curCtx (pa + 40)
    (fun j => Dtb.byte dt (40 + j)) (dt.size - 40) ram (by
      intro j hj
      rw [(BootImage.ram_offset ram j hj).2, base, Nat.add_assoc]
      exact i.blob img firmware _ (by omega)) ((afterTree r pa).sound free) (fun _ hp => hp)
  have join : fileBytes (GF := GF) pa dt ⊣⊢ iprop(Rust.Fdt.headerAt pa (Dtb.byte dt) ∗
      ([∗list] j ∈ List.range (dt.size - 40),
        ((pa + 40) + BitVec.ofNat 64 j) ↦ₘ Dtb.byte dt (40 + j))) := by
    unfold fileBytes Rust.Fdt.headerAt Rust.Fdt.bytePA
    rw [show List.range dt.size = List.range (40 + (dt.size - 40)) by rw [Nat.add_sub_of_le len],
      List.range_add]
    refine BigSepL.bigSepL_append.trans ?_
    rw [BigSepL.bigSepL_map]
    simp only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.ofNat_eq_ofNat]
    exact .rfl
  dsimp only
  iintro ⟨Hhead, Hpool⟩
  icases bytes $$ Hpool with ⟨Hbody, Hpool⟩
  iframe Hpool
  iapply join.2
  iframe Hhead
  iexact Hbody

include i in
/-- Every byte of a fully mapped file has a data-load translation on
the installed linear leaf, including bytes beyond the first 40. -/
theorem translateByte [BootWindow] (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (mapped : pa.toNat + dt.size ≤ 2^39) (j : Nat) (hj : j < dt.size) :
    inRam (pa + BitVec.ofNat 64 j) 1 ∧
    transSpecA cpu c (T (GF := GF) cpu) (Rust.linearVA pa + BitVec.ofNat 64 j)
      (.Load .Data) (pa + BitVec.ofNat 64 j) := by
  refine ⟨platform.compatible.toValid.bank.subrange i.dtb_ram j 1 hj (by omega), ?_⟩
  refine translateLinear cpu hc _ _ _ (Or.inr (Or.inl rfl)) ⟨?_, ?_, ?_⟩
  · simp [Rust.linearVA]; omega
  · simp [Rust.linearVA]; omega
  · apply BitVec.eq_of_toNat_eq
    simp [physLinear, Rust.linearVA]
    omega

end M0.Runtime.Input
