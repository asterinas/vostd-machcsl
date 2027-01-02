import M0.Runtime.Kspace.Table.Boot.Replaced
import M0.Runtime.Kspace.Table.Boot.AfterReturn
import M0.Runtime.Kspace.Table.DirectMap.Tail

/-! On a vacant replacement no old payload needs destruction.
Recover the caller's saved registers and the live cursor object
for the tail jump to move_forward. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}
variable {word : PAddr}

def forwardRows := replacedRows ++ Tail.rows

def AtForward (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ u v, Replaced img b s u r a x word ∧ AtMap img b v r a x ∧ Tail.Post u t v.regs

theorem AtForward.fields (h : AtForward img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    Cursor.New.Return.Object t.mem (a+4096) b.limit cursorDepth (Stack.addr cursorDepth + 48) ∧
    Walk.StackSpace t.mem ∧ t.regs.get 2 = Stack.addr cursorDepth ∧
    t.regs.get 1 = DirectMap.returnPC ∧ t.regs.get 10 = Stack.addr cursorDepth + 48 := by
  obtain ⟨_,_,⟨_,done,out⟩,⟨_,_,invoked⟩,tail⟩ := h
  obtain ⟨held,parent,child⟩ := done.keep p cov small out
  obtain ⟨_,_,call⟩ := invoked.trace
  rw [tail.mem]
  refine ⟨held,parent,child,done.object p cov small out,out.space,tail.stack.trans call.stack,
    tail.ra.trans call.ra,?_⟩
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := done
  obtain ⟨_,_,_,_,_,_,branch⟩ := seen
  rw [tail.cursor,out.regs]
  exact branch.savedCursor

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem toForward (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) forwardRows KA.moveForward
      iprop(∃ t : State, ⌜AtForward img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  apply (replaced (rsw := rsw) cpu hc image p cov ram h yes small isa).bind
    (own := fun v : State => iprop(v.own cpu ∗ mappedPage b real r a word))
  intro v installed
  obtain ⟨_,done,out⟩ := installed
  obtain ⟨u,prior,stack,saved⟩ := done.saved p cov small out
  have ready : Tail.Ready v u.regs cursorDepth :=
    ⟨by decide +kernel,out.stack,stack,saved,out.result⟩
  obtain ⟨t,path,post⟩ := Tail.run cpu hc image (Tree.access cpu hc b rsw) ready
  apply (path.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨v,u,⟨_,done,out⟩,prior,post⟩

end M0.Runtime.Kspace.Table.Boot
