import M0.Runtime.Kspace.Pool.Miss.Frame.Code
import M0.Runtime.Metadata.Callee.Frame
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Both BuddySet implementations save ra and all twelve callee-saved registers.
Any nonzero order takes the search branch. Only the thirteen spill
words can change, so the rest of the new frame remains available. -/
namespace M0.Runtime.Kspace.Pool.Miss.Frame
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris

def frameSize : BitVec 12 := -Miss.frameShift
abbrev slots := Callee.Frame.slots frameSize
abbrev spills (r : RegMap) := Callee.Frame.writes frameSize Miss.stack r

structure Ready (s : State) : Prop where
  sp : s.regs.get 2 = Pool.stack
  order : s.regs.get 11 ≠ 0
  framed : Framed s.mem

structure Post (s t : State) (base : PAddr := Miss.stack)
    (size : BitVec 12 := frameSize) : Prop where
  sp : t.regs.get 2 = base
  order : t.regs.get 9 = s.regs.get 11
  keeps : ∀ k : BitVec 5, k ∉ [2,9] → t.regs.get k = s.regs.get k
  saved : Callee.Frame.Saved size base s.regs t.mem
  writes : Writes s.mem t.mem (Callee.Frame.first size base) 104

namespace Post
variable {s t : State} {base : PAddr} {size : BitVec 12} (h : Post s t base size)
include h

theorem ra : t.regs.get 1 = s.regs.get 1 := h.keeps _ (by decide)
theorem gp : t.regs.get 3 = s.regs.get 3 := h.keeps _ (by decide)
theorem bytes : t.regs.get 8 = s.regs.get 8 := h.keeps _ (by decide)
theorem a0 : t.regs.get 10 = s.regs.get 10 := h.keeps _ (by decide)
theorem pool : t.regs.get 21 = s.regs.get 21 := h.keeps _ (by decide)

theorem framed (g : Framed s.mem) : Framed t.mem := g.keep h.writes.toShape

end Post

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post s)

end M0.Runtime.Kspace.Pool.Miss.Frame
