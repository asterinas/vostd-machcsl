import M0.Runtime.Kspace.Table.Cursor.Approach.Lock
import M0.Runtime.Kspace.Table.Boot.Nodes

/-! Use the completed root directly in the cursor. The caller's
physical upper bound was loaded during boot, and the narrow walk
reads the very first child allocated from the root's batch. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

theorem Completed.approach (h : Completed img b s r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Cursor.Approach.Ready b.ram s a b.limit (a+4096) x cursorDepth (result b r a).page := by
  refine ⟨h.cursor p cov,?_,by decide +kernel,h.lookup⟩
  obtain ⟨_,_,_,closed,_⟩ := h
  exact closed.frame.aligned

def directRows := Cursor.Approach.lockRows
def directPC := Cursor.Lock.exitPC

def Directed (img : Image) (b : BootConfig) (t : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  ∃ s, Completed img b s r a x ∧ Cursor.Approach.Locked b s t a b.limit (a+4096) x cursorDepth

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem advanceCursor (done : Completed img b s r a x) (enoughRAM : enough b = true) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg resumedPC iprop(s.own cpu ∗ remaining b real r a)
      directRows directPC
      iprop(∃ t : State, ⌜Directed img b t r a x⌝ ∗ t.own cpu ∗ remaining b real r a) := by
  rw [resumed,remaining,ite_eq_left enoughRAM]
  unfold directRows directPC
  intro code valid
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage,Hpool⟩,HΦ⟩
  ihave %node := done.chosenNode (GF := GF) p $$ Hm
  obtain ⟨t,path,out⟩ := Cursor.Approach.lock (rsw := rsw) cpu hc image p cov ram
    (done.approach p cov) node
  have run := path code valid
  unfold Binary.resumeAt State.own at run
  iapply run
  iframe Hw Hc Hclk Hp HT Hr Hm Hpage
  iintro Hc Hclk Hp HT ⟨Ht,Hpage⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht Hpage Hpool
  ipureintro
  exact ⟨s,done,out⟩

end M0.Runtime.Kspace.Table.Boot

