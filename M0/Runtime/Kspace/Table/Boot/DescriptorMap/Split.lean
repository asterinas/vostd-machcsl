import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Outcome

/-! Arrange the resources in the same order at the three possible
cursor returns. Only the selected node will be lent to the mapper. -/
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

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (real : BootImage)

theorem existing (r : FreeRAM) (a parent : PAddr) (stop : lower b = false) :
    reserved (GF := GF) b real r a parent ⊣⊢
      block parent 4096 (fun _ => 0) ∗ real.pool (unspent b r a).free := by
  simp only [reserved,node,inventory,parents,stop,Bool.false_eq_true,ite_false,reservePool]
  constructor
  · iintro ⟨Ht,Hp,_⟩
    iframe Ht Hp
  iintro ⟨Ht,Hp⟩
  iframe Ht Hp

theorem allocated (r : FreeRAM) (a parent : PAddr) (go : lower b = true) :
    reserved (GF := GF) b real r a parent ⊣⊢
      (block (Allocate.guardPage b r a) 4096 (fun _ => 0) ∗ Allocate.residual b real r a) ∗
      block parent 4096 (Allocate.page b r a) := by
  simp only [reserved,node,inventory,parents,go,ite_true,Allocate.residual,Allocate.resultPool]
  split
  · constructor
    · iintro ⟨Hg,Hp,Ha,Hc⟩
      iframe Hg Hc Hp Ha
    iintro ⟨⟨Hg,Hc,Hp⟩,Ha⟩
    iframe Hg Hp Ha Hc
  constructor
  · iintro ⟨Hg,Hp,Ha,_⟩
    iframe Hg Hp Ha
  iintro ⟨⟨Hg,Hp⟩,Ha⟩
  iframe Hg Hp Ha

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
