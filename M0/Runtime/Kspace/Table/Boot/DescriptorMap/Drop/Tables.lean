import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Direct
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Outer
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Locks

/-! Give the release routine precisely the pages it reads and frame
the remainder. Each case returns the entire original table inventory. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open DirectMap
open Cursor.Dfs.Start (Slice Depth)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u v z : State} {a word parent child : PAddr}
    {r : FreeRAM} {m : Memory} {i d : Nat} {l : Depth} {f : Bytes}

variable {real : BootImage}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem releaseTables (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (h : Post b s t (node b r a parent))
    (held : Locks b s.mem r a parent) (word : PAddr) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ tables b real r a parent (data b word)) Release.Branch.program returnPC
      iprop(u.own cpu ∗ tables b real r a parent (data b word)) ∧
      Release.Branch.Returned b t u (node b r a parent) cursorDepth (allow b r a parent) := by
  have top : allow b r a parent (node b r a parent) := .inl rfl
  have bottom : allow b r a parent (destination b r a parent) := .inr (.inl rfl)
  let pool : IProp GF := real.pool (balance b r a).pool.free
  by_cases same : (width b).tag = (livePage b).tag
  · obtain ⟨u,path,ret⟩ := releaseDirect (rsw := rsw) cpu hc image p cov ram small region done h
      held.root held.rootRegion (Page.tag_injective same) top word
    refine ⟨u,?_,ret⟩
    simp only [tables,branchPages,destination,ite_eq_left same]
    apply (path.frame pool).consequence
    · iintro ⟨Hs,Hpage,Hpool,_⟩
      iframe Hs Hpage Hpool
    iintro ⟨⟨Hs,Hpage⟩,Hpool⟩
    iframe Hs Hpage Hpool
  have lock := held.leaf
  rcases shape p small region same with ⟨second,base,one⟩ | ⟨third,large,one⟩ | ⟨third,base,two⟩
  · have dest := short same one r a parent
    rw [dest,base] at lock
    rw [dest] at bottom
    obtain ⟨u,path,ret⟩ := releasePair (rsw := rsw) (inv := inventory b r a)
      cpu hc image p cov ram small region done h held.root held.rootRegion second base lock top bottom
    refine ⟨u,?_,ret⟩
    simp only [tables,branchPages,ite_eq_right same,one,Bool.false_eq_true,ite_false]
    apply (path.frame iprop(block (destination b r a parent) 4096 (data b word) ∗ pool)).consequence
    · iintro ⟨Hs,Hleaf,Hpool,Htop,_⟩
      iframe Hs Htop Hleaf Hpool
    iintro ⟨⟨Hs,Htop⟩,Hleaf,Hpool⟩
    iframe Hs Hleaf Hpool Htop
  · have dest := short same one r a parent
    have mapped := held.leafRegion
    rw [dest,large] at lock
    rw [dest] at bottom mapped
    have no : width b ≠ .base := by rw [large]; intro e; cases e
    obtain ⟨u,path,ret⟩ := releaseThird (rsw := rsw) (inv := inventory b r a)
      cpu hc image p cov ram small region done h held.root held.rootRegion third (.inr large)
      lock mapped (fun e => (no e).elim) top bottom (fun e => (no e).elim) word
    have inner : innerPage b (inventory b r a) word = data b word := by
      rw [innerPage,ite_eq_right (by rw [large]; decide +kernel)]
    rw [inner] at path
    refine ⟨u,?_,ret⟩
    simp only [tables,branchPages,ite_eq_right same,dest,one,Bool.false_eq_true,ite_false]
    apply (path.frame pool).consequence
    · iintro ⟨Hs,Hleaf,Hpool,Htop,_⟩
      iframe Hs Htop Hleaf Hpool
    iintro ⟨⟨⟨Hs,Htop⟩,Hleaf⟩,Hpool⟩
    iframe Hs Hleaf Hpool Htop
  have dest := long same two r a parent
  rw [dest,base] at lock
  rw [dest] at bottom
  obtain ⟨u,path,ret⟩ := releaseThird (rsw := rsw) (inv := inventory b r a)
    cpu hc image p cov ram small region done h held.root held.rootRegion third (.inl base)
    (held.mid two) (held.midRegion two) (fun _ => lock) top (.inr (.inr ⟨two,rfl⟩))
    (fun _ => bottom) word
  rw [innerPage,ite_eq_left (by rw [base]; rfl)] at path
  refine ⟨u,?_,ret⟩
  simp only [tables,branchPages,ite_eq_right same,two,ite_true]
  apply (path.frame iprop(block (destination b r a parent) 4096 (data b word) ∗ pool)).consequence
  · iintro ⟨Hs,Hleaf,Hpool,Htop,Hmiddle⟩
    iframe Hs Htop Hmiddle Hleaf Hpool
  iintro ⟨⟨⟨Hs,Htop⟩,Hmiddle⟩,Hleaf,Hpool⟩
  iframe Hs Hleaf Hpool Htop Hmiddle

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
