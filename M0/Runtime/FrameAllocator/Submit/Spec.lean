import M0.Runtime.FrameAllocator.Submit.Code
import M0.Runtime.FrameAllocator.Iterator.Spec
import M0.Runtime.FrameAllocator.Begin.Spec
import M0.Runtime.FrameAllocator.Feed.Globals

/-! Actual arguments for the first call of the frame allocator.
The available RAM below the kernel image precedes all boot allocations.
Keep the iterator position for resuming the remainder of the table. -/
namespace M0.Runtime.FrameAllocator.Submit
open MachCSL M0.Early M0.Regions.Normalize Metadata Metadata.Borrow Allocation Pools
open Scan (Interval)
open Iris

def initial (b : BootConfig) : Interval := ⟨b.base,KA.linked.physBase⟩
def outer (b : BootConfig) (c : Cursors) := cut (initial b) (lower b c.low.tail)
def inner (b : BootConfig) (c : Cursors) := upper b c.high.tail
def firstItem : Iterator.Item := ⟨.left,.left⟩

structure Post (b : BootConfig) (c : Cursors) (img : Image) (s t : State) : Prop where
  ready : Feed.Log.Ready t b.base KA.linked.physBase
  frames : Mark.Classified b c t.mem
  globals : Feed.Globals img t.mem
  inputs : Inputs (layoutFor b).regions b c.low.tail c.high.tail t.mem
  args : Iterator.Arguments 6 1 (outer b c) (inner b c) firstItem t
  ordered : b.base < KA.linked.physBase
  edit : Edit s.mem t.mem
  gp : t.regs.get 3 = s.regs.get 3

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Cursors) (img : Image) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post b c img s)

end M0.Runtime.FrameAllocator.Submit
