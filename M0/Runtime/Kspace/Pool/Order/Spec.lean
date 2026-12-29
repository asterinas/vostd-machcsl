import M0.Runtime.Kspace.Pool.Order.Code
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! The cache refill requests eight pages at page alignment. The size
operand is already reduced to the number of pages minus one. -/
namespace M0.Runtime.Kspace.Pool.Order
open MachCSL M0.Early Allocation Metadata.Borrow Iris

structure Ready (s : State) : Prop where
  alignment : s.regs.get 10 = 4096
  width : s.regs.get 11 = 64
  pages : s.regs.get 13 = 7
  localPool : s.regs.get 21 = KA.localPool

structure Post (s t : State) : Prop where
  pool : t.regs.get 10 = KA.localPool + 8
  order : t.regs.get 11 = 3
  savedOrder : t.regs.get 9 = 3
  savedPool : t.regs.get 18 = KA.localPool + 8
  global : t.regs.get 22 = KA.globalPoolSize
  ra : t.regs.get 1 = returnPC
  gp : t.regs.get 3 = s.regs.get 3
  sp : t.regs.get 2 = s.regs.get 2
  s0 : t.regs.get 8 = s.regs.get 8
  s5 : t.regs.get 21 = s.regs.get 21
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post s)

end M0.Runtime.Kspace.Pool.Order
