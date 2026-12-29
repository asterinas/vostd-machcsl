import M0.Runtime.FrameAllocator.Resume.Code
import M0.Runtime.FrameAllocator.Iterator.Spec
import M0.Runtime.FrameAllocator.Feed.Spec

/-! Across the callback, carry only callee-save registers and stack
slots. The previous output registers can be freely clobbered. -/
namespace M0.Runtime.FrameAllocator.Resume
open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Scan (Interval)
open FrameAllocator.Iterator (Item nested successor)
open Take (stack)
open PadIntegral (Read)
open Iris

structure Spilled (p : Pair) (d : Interval) (x : Item) (m : Memory) : Prop where
  resume : Read imageBank m (stack+8) 8 1
  exclude : Iterator.Exclusions m d
  nextLo : Read imageBank m (stack+120) 8 0
  nextHi : Read imageBank m (stack+128) 8 0
  hi : Buffered m (stack+216) (nested p d x.outer)
  lo : Buffered m (stack+328) p

structure Saved (n j : Nat) (p : Pair) (d : Interval) (x : Item) (r : RegMap) : Prop where
  sp : r.get 2 = stack
  index : r.get 8 = x.inner.index
  limit : r.get 9 = Mark.cursor n
  lo : r.get 18 = p.right.lo
  active : r.get 22 = 1
  outer : r.get 23 = x.outer.index
  hi : r.get 24 = p.right.hi
  ptr : r.get 25 = Mark.cursor (j+1)
  rightLo : r.get 26 = (nested p d x.outer).right.lo
  rightHi : r.get 27 = (nested p d x.outer).right.hi

structure Ready (n j : Nat) (p : Pair) (d : Interval) (x : Item) (s : State) : Prop where
  regs : Saved n j p d x s.regs
  spilled : Spilled p d x s.mem
  space : Walk.StackSpace s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (n j : Nat) (p : Pair) (d : Interval) (x : Item) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry (Iterator.dest (successor p d x)) sites s
    (Iterator.Post n j p d (successor p d x) s)

end M0.Runtime.FrameAllocator.Resume
