import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Acquire

/-! Retain the installed parent PTE and any intermediate child
when returning from the already-locked cursor path. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem after (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) (go : lower b = true)
    (locked : Allocate.Locked img b t u r a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Lock.savePC
      iprop((u.own cpu ∗ block (Allocate.guardPage b r a) 4096 (fun _ => 0) ∗
        Allocate.residual b real r a) ∗ block (t.regs.get 9) 4096 (Allocate.page b r a))
      Cursor.New.Locked.rows DirectMap.Next.returnPC
      iprop(∃ z : State, ⌜Opened img b s z r a x word (t.regs.get 9)⌝ ∗
        z.own cpu ∗ reserved b real r a (t.regs.get 9)) := by
  obtain ⟨z,path,done⟩ := completeLock (rsw := rsw) cpu hc image p cov ram small h go locked
  apply ((path.frame (Allocate.residual b real r a)).frame
    (block (t.regs.get 9) 4096 (Allocate.page b r a))).consequence
  · iintro ⟨⟨Hu,Hn,Hr⟩,Hp⟩
    iframe Hu Hn Hr Hp
  iintro ⟨⟨⟨Hz,Hn⟩,Hr⟩,Hp⟩
  iexists z
  iframe Hz
  isplitl []
  · ipureintro
    simp only [Opened,node,guard,inventory,go,ite_true]
    exact done
  iapply (allocated real r a (t.regs.get 9) go).2
  iframe Hn Hr Hp

omit cov in
theorem mapRequest (region : Backed b) (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) (out : Opened img b s z r a x word (t.regs.get 9)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Next.returnPC
      iprop(z.own cpu ∗ owned b real r a word (t.regs.get 9)) firstRows KA.cursorMap
      iprop(∃ parent : PAddr, ∃ v : State, ⌜Mapping img b s v r a x word parent⌝ ∗
        v.own cpu ∗ owned b real r a word parent) := by
  have path := first (rsw := rsw) cpu hc image p ram small region out
  apply (path.frame (owned b real r a word (t.regs.get 9))).consequence .rfl
  iintro ⟨⟨%v,%req,Hv⟩,Hf⟩
  iexists (t.regs.get 9),v
  iframe Hv Hf
  ipureintro
  exact ⟨⟨t,h,rfl⟩,req⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
