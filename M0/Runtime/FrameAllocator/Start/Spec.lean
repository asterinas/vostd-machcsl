import M0.Runtime.FrameAllocator.Start.Code
import M0.Runtime.FrameAllocator.Take.Spec
import M0.Runtime.Metadata.Mark.Start.Spec

/-! In addition to the two early allocator ranges the iterator stores
a third, empty exclusion interval. Keep the interval data separate
from its temporary register and scratch area. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize
open Take (stack)
open PadIntegral (Read)

structure Registers (r : RegMap) (n : Nat) : Prop where
  sp : r.get 2 = stack
  limit : r.get 9 = Mark.cursor n
  high : r.get 5 = stack+48
  third : r.get 6 = stack+104
  second : r.get 7 = stack+216
  first : r.get 28 = stack+328
  usable : r.get 29 = 8
  two : r.get 30 = 2
  empty : r.get 31 = stack+64
  traceLevel : r.get 1 = 6

structure ZeroPair (m : Memory) : Prop where
  lo : Read imageBank m (stack+64) 8 0
  hi : Read imageBank m (stack+72) 8 0

structure Inputs (rs : List Region) (a : Arena) (low high : PAddr) (m : Memory) : Prop where
  table : Mark.Table rs m
  space : Walk.StackSpace m
  cached : Take.Cached m a low high
  empty : ZeroPair m

namespace Start

structure Ready (rs : List Region) (s : State) : Prop where
  sp : s.regs.get 2 = stack
  table : Mark.Table rs s.mem
  space : Walk.StackSpace s.mem

structure Post (rs : List Region) (s t : State) : Prop where
  regs : Registers t.regs rs.length
  cursor : t.regs.get 10 = Mark.cursor 0
  first : t.regs.get 25 = Mark.cursor 0
  gp : t.regs.get 3 = s.regs.get 3
  empty : ZeroPair t.mem
  writes : Writes s.mem t.mem (physical (stack+64)) 16

open Iris

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (rs : List Region) : Binary.Contract GF :=
  Segment.contract cpu entry loopPC sites s (Post rs s)

end Start
end M0.Runtime.FrameAllocator
