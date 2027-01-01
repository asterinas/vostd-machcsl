import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Pages
import M0.Runtime.Kspace.Table.Cursor.Child.Link
import M0.Runtime.Kspace.Table.Cursor.Lock.Link

/-! The descriptor mapping begins with the same live guard array, saved
frame and direct-map resources as the first cursor. Its source location,
interval and table differ. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

def lower (b : BootConfig) :=
  Cursor.Child.descend (stopAtChild b) (descriptorStart b) (descriptorEnd b)

def lockPC (b : BootConfig) := Cursor.Child.target (lower b)
def probeRows := selectionRows ++ Cursor.Child.probeRows

structure StateAt (b : BootConfig) (s : State) (child : PAddr) : Prop where
  ready : Cursor.Child.Ready s child (descriptorStart b) (descriptorEnd b)
  stack : s.regs.get 2 = Cursor.New.sp cursorDepth
  bias : s.regs.get 25 = Setup.metaBase
  space : Walk.StackSpace s.mem
  args : Cursor.New.FrameArgs s.mem cursorDepth DirectMap.Next.location (descriptorEnd b)

theorem start (p : Plan b) (small : Cursor.wide b.limit = false)
    (h : Selected img b s t r a x word) : StateAt b t (t.regs.get 9) := by
  obtain ⟨q,c,first,_,_,_,rfl⟩ := h.trace
  obtain ⟨u,done,out⟩ := first.trace
  have keep := Cursor.Find.kept q a c 448 (result b r a).page
  refine ⟨⟨rfl,(keep 19 (by decide)).trans out.start,(keep 24 (by decide)).trans out.last,
    (keep 20 (by decide)).trans out.top,rfl,(keep 26 (by decide)).trans out.base⟩,
    (keep 2 (by decide)).trans out.stack,(keep 25 (by decide)).trans out.bias,out.space,?_⟩
  have req := done.request p small
  have space : Walk.StackSpace (Cursor.New.pushed u cursorDepth).mem :=
    fun ok => (Cursor.New.pushEdits req.toCheckArgs).has (req.space ok)
  change Cursor.New.FrameArgs q.mem _ _ _
  rw [out.image]
  exact req.layout.arguments _ _ space

structure Probed (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ q, Selected img b s q r a x word ∧
    Cursor.Child.Probed q t (descriptorStart b) (lower b)

theorem Probed.mapping (h : Probed img b s t r a x word) :
    ∃ u, Final img b s u r a x word := by
  obtain ⟨_,pre,_⟩ := h.trace
  exact pre.mapping

theorem Probed.prepare (h : Probed img b s t r a x word) (p : Plan b)
    (small : Cursor.wide b.limit = false) (node : Cursor.Node b t.mem (t.regs.get 9) 3) :
    ∃ y, Cursor.Lock.ReadyAt b t (t.regs.get 9) b.limit y cursorDepth
      DirectMap.Next.location (descriptorStart b) (descriptorEnd b) := by
  rw [show (3 : BitVec 8) = Cursor.Lock.byteLevel b.limit by
    rw [Cursor.Lock.byteLevel,Cursor.level,small]; rfl] at node
  obtain ⟨y,cell⟩ := Cursor.Lock.Cell.ofNode node
  obtain ⟨q,pre,out⟩ := h.trace
  have init := start p small pre
  refine ⟨y,cell,(out.kept 2 (by decide)).trans init.stack,rfl,
    (out.kept 19 (by decide)).trans init.ready.start,(out.kept 25 (by decide)).trans init.bias,
    cursorRoom,by decide +kernel,?_,?_⟩
  · rw [out.mem]; exact init.space
  rw [out.mem]; exact init.args


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
