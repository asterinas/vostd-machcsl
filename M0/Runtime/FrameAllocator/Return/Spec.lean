import M0.Runtime.FrameAllocator.Return.Code
import M0.Runtime.FrameAllocator.Take.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Same physical save slots as the preceding metadata initializer.
The caller takes its two descriptor bounds back in s0 and s1. -/
namespace M0.Runtime.FrameAllocator.Return
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris

structure Ready (r : RegMap) (s : State) : Prop where
  saved : Take.Saved r s.mem
  sp : s.regs.get 2 = Take.stack
  stack : r.get 2 = KernelInit.linked.second
  ra : r.get 1 = exitPC

structure Post (r : RegMap) (s t : State) : Prop where
  mem : t.mem = s.mem
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  gp : t.regs.get 3 = s.regs.get 3

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post r s)

end M0.Runtime.FrameAllocator.Return
