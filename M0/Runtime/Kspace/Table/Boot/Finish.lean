import M0.Runtime.Kspace.Table.Boot.Scan
import M0.Runtime.Kspace.Table.Cursor.Approach.Finish

/-! The completed cursor now belongs to the original caller.
The call to memcpy takes the remaining 80 bytes of its return slot. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode
open Cursor.Dfs

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def copyPC := Cursor.Copy.exitPC
def Prepared (img : Image) (b : BootConfig) (v : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  ∃ u q, Scanned img b u r a x ∧ Cursor.Approach.Finished u q v (scanTable a b.limit) b.limit cursorDepth ∧
    SegmentRegs b v.regs ∧ v.regs.get 8 = Slot.va a 0

theorem Completed.segment (h : Completed img b s r a x) : SegmentRegs b s.regs := by
  obtain ⟨_,⟨_,seg⟩,_,closed,_⟩ := h
  obtain ⟨_,left⟩ := closed.trace
  exact ⟨(left.restored 9 (by decide)).trans seg.1,(left.restored 18 (by decide)).trans seg.2⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov

theorem toCopy (h : Scanned img b u r a x) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg scanPC
      iprop(u.own cpu ∗ remaining b real r a) Cursor.Approach.finishRows copyPC
      iprop(∃ v : State, ⌜Prepared img b v r a x⌝ ∗ v.own cpu ∗ remaining b real r a) := by
  have before := h
  obtain ⟨t,_,⟨_,done,locked⟩,_,restored,_⟩ := h
  obtain ⟨v,path,q,out,lo,hi,root⟩ := Cursor.Approach.finish cpu hc image (Tree.access cpu hc b rsw)
    p (done.approach p cov) locked restored
  apply (path.frame _).consequence .rfl
  iintro H
  iexists v
  iframe H
  ipureintro
  exact ⟨u,q,before,out,⟨lo.trans done.segment.1,hi.trans done.segment.2⟩,root⟩

end M0.Runtime.Kspace.Table.Boot
