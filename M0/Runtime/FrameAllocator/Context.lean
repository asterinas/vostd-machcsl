import M0.Runtime.FrameAllocator.Stack
import M0.Runtime.FrameAllocator.Feed.Preserve
import M0.Runtime.FrameAllocator.Begin.Link
import M0.Runtime.Metadata.Borrow.Entry

/-! Derive the runtime logger state and stack layout at the first
allocator iteration from the state immediately after the first log. -/
namespace M0.Runtime.FrameAllocator
open MachCSL LeanRV64D M0.Early Allocation Metadata Metadata.Borrow Pools

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536

structure Context (img : Image) (m : Memory) : Prop where
  globals : Feed.Globals img m
  stack : Framed m

variable {img : Image} {b : BootConfig} {c : Cursors}
  {origin s u v w z t : State} {xs : Bytes}

theorem Context.start
    (globals : Feed.Globals img origin.mem)
    (stack : ∃ ys m, origin.mem = stackArea ys :: m)
    (p : Plan b)
    (done : Descriptor.Done b origin xs s) (writes : Slot.Retained s.mem v.mem)
    (collect : Inventory.Completed b c v w) (mark : Mark.Loop.Complete b c w z)
    (start : Begin.Post b c z t) : Context img t.mem := by
  obtain ⟨mid,take,_,last⟩ := start.trace
  refine ⟨((globals.metadata p done writes collect mark).take take).keep last.writes,?_⟩
  have before : Framed (Descriptor.extend b origin xs).mem := by
    obtain ⟨ys,m,e⟩ := stack
    refine ⟨Descriptor.spanFor b xs,ys,m,?_,Nat.lt_of_lt_of_le (by decide +kernel) (Descriptor.above p)⟩
    exact congrArg (List.cons (Descriptor.spanFor b xs)) e
  obtain ⟨a,entry,initialized⟩ := done.execution
  have captured := before.keep (((entryShape entry).trans initialized.toShape).trans writes.toShape)
  obtain ⟨_,loop,finish⟩ := mark.trace
  have marked := captured.keep (((afterInventoryShape collect).trans loop.preserved.shape).trans finish.shape)
  exact marked.keep (take.shape.trans last.writes.toShape)

end M0.Runtime.FrameAllocator
