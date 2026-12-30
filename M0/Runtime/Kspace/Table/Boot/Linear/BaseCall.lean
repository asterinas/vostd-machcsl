import M0.Runtime.Kspace.Table.Boot.Linear.AfterSecond
import M0.Runtime.Kspace.Table.Boot.Linear.LeafCall

/-! Reuse the replacement call on the new base-page table.
Its parent remains owned with the branch in slot zero. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

variable {b : BootConfig} {w v j y : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {real : BootImage}

abbrev BaseCall (b : BootConfig) (y v : State) := SlotCall b y v .base

theorem AfterSecond.region (after : AfterSecond b j y child) :
    Memset.Region b.ram child 4096 := by
  obtain ⟨_,_,args⟩ := after.trace
  exact args.region

theorem toBaseCall [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
    (attached : Reattached img b w j r a word) (after : AfterSecond b j y (nestedPage b r a)) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(y.own cpu ∗ nestedPages b real r a word) Replace.rows KA.pteReplace
      iprop(v.own cpu ∗ nestedPages b real r a word) ∧ BaseCall b y v := by
  obtain ⟨_,step,args⟩ := after.trace
  obtain ⟨_,_,_,second,_,_,_,_⟩ := attached.trace
  obtain ⟨_,_,_,_,_,served⟩ := second.pick
  obtain ⟨v,path,out⟩ := CheckedSlot.replace (rsw := rsw) cpu hc image ram args step rfl
    served.input.frame (baseIndex (Cursor.Range.ofPlan p cov))
  refine ⟨v,?_,out⟩
  unfold nestedPages
  apply (path.frame iprop(block (newPage b r a) 4096 (nestedTable b r a) ∗
    nestedRest b real r a word)).consequence
  · iintro ⟨Hy,Hparent,Hchild,Hrest⟩
    iframe Hy Hchild Hparent Hrest
  iintro ⟨⟨Hv,Hchild⟩,Hparent,Hrest⟩
  iframe Hv Hparent Hchild Hrest

end M0.Runtime.Kspace.Table.Boot.Linear
