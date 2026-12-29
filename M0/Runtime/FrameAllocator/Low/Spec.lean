import M0.Runtime.FrameAllocator.Low.Code
import M0.Runtime.FrameAllocator.Find.Spec
import M0.Runtime.FrameAllocator.Difference
import M0.Runtime.FrameAllocator.Scratch

/-! A pool cut yields two intervals. The first is read through the
iterator's stack buffer and the second is also kept in registers.
The iterator may skip either or both if they are empty. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize
open Take (stack)
open Scan (Interval)
open PadIntegral (Read)
open Iris

structure Buffered (m : Memory) (address : PAddr) (p : Pair) : Prop where
  start : Read imageBank m address 8 p.left.lo
  stop : Read imageBank m (address+8) 8 p.left.hi
  third : Read imageBank m (address+16) 8 p.right.lo
  last : Read imageBank m (address+24) 8 p.right.hi

structure AtRow (r : RegMap) (n j : Nat) : Prop extends Registers r n where
  nextRow : r.get 25 = Mark.cursor (j+1)

namespace Low

structure Ready (n j : Nat) (x : Region) (d : Interval) (s : State) : Prop where
  regs : AtRow s.regs n j
  record : Mark.Select.Record s.mem j x
  lo : Read imageBank s.mem (stack+32) 8 d.lo
  hi : Read imageBank s.mem (stack+40) 8 d.hi
  space : Walk.StackSpace s.mem

structure Positioned (n j : Nat) (p : Pair) (t : State) : Prop where
  regs : AtRow t.regs n j
  stored : Buffered t.mem (stack+328) p
  rightLo : t.regs.get 18 = p.right.lo
  rightHi : t.regs.get 24 = p.right.hi
  index : t.regs.get 23 = 0
  first : t.regs.get 22 = 0
  initial : t.regs.get 16 = 0

structure Post (n j : Nat) (p : Pair) (s t : State) : Prop extends Positioned n j p t where
  gp : t.regs.get 3 = s.regs.get 3
  scratch : Scratch s.mem t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (n j : Nat) (x : Region) (d : Interval) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post n j (cut (source x) d) s)

end Low
end M0.Runtime.FrameAllocator
