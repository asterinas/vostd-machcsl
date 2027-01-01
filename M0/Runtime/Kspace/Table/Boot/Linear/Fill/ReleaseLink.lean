import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ReleaseProof

/-! Frame out all pages except the two inspected by the release
scan. Even a partially populated base-page table is never read. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem lend (real : BootImage) (r : FreeRAM) (a word : PAddr)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    owned (GF := GF) b real r a word ⊢
      (block (a+4096) 4096 (finalTable b r a word) ∗
      block (newPage b r a) 4096 (middlePage b r a word)) ∗
      ((block (a+4096) 4096 (finalTable b r a word) ∗
      block (newPage b r a) 4096 (middlePage b r a word)) -∗ owned b real r a word) := by
  iintro Hp
  icases views b real r a word $$ Hp with ⟨Hr,Ho,Hl,Hclose⟩
  unfold middlePage activeTable lowerTables
  simp only [ite_eq_right rest]
  split
  · split
    · iframe Ho Hl
      iintro ⟨Ho,Hl⟩
      iapply Hclose $$ Hr Ho Hl
    icases Hl with ⟨Hm,Hn⟩
    iframe Ho Hm
    iintro ⟨Ho,Hm⟩
    iapply Hclose $$ Hr Ho
    iframe Hm Hn
  icases Hl with ⟨Hm,Hn⟩
  iframe Ho Hm
  iintro ⟨Ho,Hm⟩
  iapply Hclose $$ Hr Ho
  iframe Hm Hn

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU)
    (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem releaseTail (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (drop : DroppedTail b t u r a word) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(u.own cpu ∗ owned b real r a word)
      Release.Branch.program (jumpPc (u.regs.get 1)) iprop(v.own cpu ∗ owned b real r a word) ∧
      Release.Branch.Returned b u v (a+4096) cursorDepth (released b r a) := by
  obtain ⟨v,path,done⟩ := releaseOuter (rsw := rsw) cpu hc image p cov ram small rest drop
  refine ⟨v,?_,done⟩
  apply (path.frame iprop((block (a+4096) 4096 (finalTable b r a word) ∗
      block (newPage b r a) 4096 (middlePage b r a word)) -∗ owned b real r a word)).consequence
  · iintro ⟨Hu,Hp⟩
    icases lend real r a word rest $$ Hp with ⟨⟨Ho,Hm⟩,Hclose⟩
    iframe Hu Ho Hm Hclose
  iintro ⟨⟨⟨Hv,Ho⟩,Hm⟩,Hclose⟩
  iframe Hv
  iapply Hclose
  iframe Ho Hm

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
