import M0.Runtime.Kspace.Pool.Miss.Return.Code
import M0.Runtime.Kspace.Pool.Miss.Frame.Spec

/-! The frame established at entry to alloc_chunk supplies every
saved word. The caller replaces the restored s3 with the success tag. -/
namespace M0.Runtime.Kspace.Pool.Miss.Return
open MachCSL M0.Early Metadata.Borrow Iris

structure Ready (s : State) (r : RegMap) : Prop where
  sp : s.regs.get 2 = Miss.stack
  saved : Metadata.Callee.Frame.Saved Frame.frameSize Miss.stack r s.mem
  ret : r.get 1 = Order.returnPC
  stack : r.get 2 = Pool.stack

structure Post (s : State) (r : RegMap) (t : State) : Prop where
  a0 : t.regs.get 10 = 0
  s3 : t.regs.get 19 = 1
  sp : t.regs.get 2 = Pool.stack
  gp : t.regs.get 3 = s.regs.get 3
  regs : ∀ k ∈ [1,2,8,9,18,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  mem : t.mem = s.mem

namespace Post
variable {s t : State} {r : RegMap} (h : Post s r t)
include h

theorem ra : t.regs.get 1 = r.get 1 := h.regs _ (by decide)
theorem s0 : t.regs.get 8 = r.get 8 := h.regs _ (by decide)
theorem s1 : t.regs.get 9 = r.get 9 := h.regs _ (by decide)
theorem s2 : t.regs.get 18 = r.get 18 := h.regs _ (by decide)
theorem s5 : t.regs.get 21 = r.get 21 := h.regs _ (by decide)
theorem s6 : t.regs.get 22 = r.get 22 := h.regs _ (by decide)

end Post

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (r : RegMap) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post s r)

end M0.Runtime.Kspace.Pool.Miss.Return
