import M0.Boot.PostFdt.PostFdtChain
import M0.Runtime.Early.EarlyStart

/-! Continuous execution from the FDT constructor's return through both
Once loops. Return a complete set of stack and global resources at the
start of the EarlyBootInfo constructor. -/

namespace M0.Rust.PostFdt
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem exitReady (blob : Addr) (r : RegMap) (w : WordArray) : Early.readyAt blob (exitRegs blob r w) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem saved_links (r : RegMap) :
    saved r 8 = (rv_pc% KA.infoOnce [14]) ∧ saved r 7 = KA.earlyInfo ∧
    outer r 1 = (rv_pc% KA.riscv_boot [123]) := ⟨rfl, rfl, rfl⟩

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem cells_two (a : Addr) (w : WordArray) :
    Block.cells (GF := GF) (series a 2 w) = words a 2 w := rfl

private theorem cells_nine (a : Addr) (w : WordArray) :
    Block.cells (GF := GF) (series a 9 w) = words a 9 w := rfl

private theorem low_slot (blob : Addr) :
    Block.cells (GF := GF) [((KA.stackTop - 0x80), blob)] ⊢ bytesPointsTo (KA.stackTop - 0x80) 8 (DFrac.own 1) blob := by
  rw [Block.cells, Block.cells]
  exact sep_emp.1

private theorem joinFrame (blob : Addr) (save spill copy g : WordArray) :
    words savePA 9 save ∗ words (savePA + 72) 2 spill ∗
      bytesPointsTo (KA.stackTop - 0x80) 8 (DFrac.own 1) blob ∗ words copyPA 7 copy ∗ words globalPA 7 g ⊢@{IProp GF}
    Block.cells (frameSlots blob save spill copy g) := by
  unfold frameSlots
  rw [← cells_nine, ← cells_two, ← cells_seven, ← cells_seven]
  iintro ⟨Hs, Ho, Hd, Hc, Hg⟩
  iapply (Block.cells_append _ _).2
  isplitr [Hg]
  · iapply (Block.cells_append _ _).2
    isplitr [Hc]
    · iapply (Block.cells_append _ _).2
      isplitr [Hd]
      · iapply (Block.cells_append _ _).2
        isplitl [Hs]
        · iexact Hs
        iexact Ho
      rw [Block.cells, Block.cells]
      iframe Hd
    iexact Hc
  iexact Hg

private theorem splitFrame (blob : Addr) (save spill copy g : WordArray) :
    Block.cells (frameSlots blob save spill copy g) ⊢@{IProp GF}
      words savePA 9 save ∗ words (savePA + 72) 2 spill ∗
      bytesPointsTo (KA.stackTop - 0x80) 8 (DFrac.own 1) blob ∗ words copyPA 7 copy ∗ words globalPA 7 g := by
  unfold frameSlots
  rw [← cells_nine, ← cells_two, ← cells_seven, ← cells_seven]
  iintro H
  icases (Block.cells_append _ _).1 $$ H with ⟨H, Hg⟩
  icases (Block.cells_append _ _).1 $$ H with ⟨H, Hc⟩
  icases (Block.cells_append _ _).1 $$ H with ⟨H, Hd⟩
  icases (Block.cells_append _ _).1 $$ H with ⟨Hs, Ho⟩
  ihave Hd := low_slot blob $$ Hd
  iframe Hd
  isplitl [Hs]
  · iexact Hs
  isplitl [Ho]
  · iexact Ho
  isplitl [Hc]
  · iexact Hc
  iexact Hg

private theorem initialSpill (s0 s1 : Addr) :
    Fdt.spills s0 s1 ⊢@{IProp GF} words (savePA + 72) 2 (initialOuter s0 s1) := by
  unfold Fdt.spills words
  simp +decide only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    Iris.Algebra.BigOpL.bigOpL_cons, Iris.Algebra.BigOpL.bigOpL_nil, initialOuter, savePA,
    KA.stackTop, Nat.reduceMul, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceSub,
    BitVec.reduceAdd, BitVec.add_zero]
  iintro ⟨H0, H1⟩
  iframe H0 H1

theorem postPath [BootWindow] (blob : Addr) (mapped : blob.toNat + 40 ≤ 2^39)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = stackVA) (len : Addr) (w : Fdt.Words)
    (copy save g : WordArray) (s0 s1 ra : Addr) :
    path (GF := GF) cpu c fdtReturn
      iprop(gprFile cpu r ∗ Fdt.result (linearVA blob) len w ∗ words copyPA 7 copy ∗
        words savePA 9 save ∗ words globalPA 7 g ∗ status oncePA 0 ∗ status earlyPA 0 ∗
        Fdt.spills s0 s1 ∗ Rust.stack ra blob)
      rows (rv_pc% KA.infoSlow [49])
      iprop(gprFile cpu (exitRegs blob r (Fdt.packAt (linearVA blob) len w)) ∗ Fdt.resultPacked (linearVA blob) len w ∗
        words copyPA 7 (Fdt.packAt (linearVA blob) len w) ∗ words savePA 9 (saved r) ∗
        words globalPA 7 (Fdt.packAt (linearVA blob) len w) ∗ status oncePA 2 ∗ status earlyPA 1 ∗
        words (savePA + 72) 2 (outer r) ∗ Rust.stack ra blob) := by
  rw [rows_eq]
  let rest := iprop(words (GF := GF) savePA 9 save ∗ words globalPA 7 g ∗ status oncePA 0 ∗
    status earlyPA 0 ∗ Fdt.spills s0 s1 ∗ Rust.stack ra blob)
  let kept := iprop(Fdt.resultPacked (GF := GF) (linearVA blob) len w ∗
    bytesPointsTo (KA.stackTop - 0x8) 8 (DFrac.own 1) ra)
  have h₁ := (copyPath (linearVA blob) (Fdt.linearVA_ne_zero mapped) cpu c hc r hsp len w copy).frame rest
  have h₂ := (chain blob cpu c hc r (Fdt.packAt (linearVA blob) len w) save g s0 s1).frame kept
  refine ((h₁.consequence ?_ ?_).append h₂).consequence .rfl ?_
  · iintro ⟨Hr, Hres, Hcopy, Hrest⟩
    iframe Hr Hcopy Hrest
    iapply Fdt.pack_result
    iexact Hres
  · unfold state Block.State.own kept rest Rust.stack
    iintro ⟨⟨Hr, Hres, Hcopy⟩, Hsave, Hg, Hf, He, Hspill, Hra, Hd⟩
    iframe Hr Hres Hf He Hra
    iapply joinFrame
    iframe Hsave Hd Hcopy Hg
    iapply initialSpill
    iexact Hspill
  · unfold state Block.State.own kept Rust.stack
    iintro ⟨⟨⟨Hr, Hslots⟩, Hf, He⟩, Hres, Hra⟩
    icases splitFrame blob _ _ _ _ $$ Hslots with ⟨Hs, Ho, Hd, Hc, Hg⟩
    iframe Hr Hf He Hres Hra Hs Ho Hd Hc Hg

end M0.Rust.PostFdt
