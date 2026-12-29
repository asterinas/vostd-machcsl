import M0.Runtime.FrameAllocator.Iterator.Code
import M0.Runtime.FrameAllocator.Iterator.Model
import M0.Runtime.FrameAllocator.Low.Spec

/-! State carried at the three levels of the nested iterator. The
inner exclusion is empty. Its second buffer entry is needed again
when the caller resumes after submitting a free interval. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Scan (Side Interval)
open Take (stack)
open PadIntegral (Read)
open Iris

structure Exclusions (m : Memory) (d : Interval) : Prop where
  lower : Read imageBank m (stack+48) 8 d.lo
  upper : Read imageBank m (stack+56) 8 d.hi
  empty : ZeroPair m

structure Ready (n j : Nat) (p : Pair) (d : Interval) (s : State) : Prop where
  pos : Low.Positioned n j p s
  exclude : Exclusions s.mem d
  space : Walk.StackSpace s.mem

structure Stable (n j : Nat) (p : Pair) (d : Interval) (s : State) : Prop where
  regs : AtRow s.regs n j
  stored : Buffered s.mem (stack+328) p
  lo : s.regs.get 18 = p.right.lo
  hi : s.regs.get 24 = p.right.hi
  base : s.regs.get 10 = d.lo
  tail : s.regs.get 12 = d.hi
  emptyLo : s.regs.get 13 = 0
  emptyHi : s.regs.get 14 = 0

structure First (n j : Nat) (p : Pair) (d : Interval) (i : Option Side) (s : State) : Prop
    extends Stable n j p d s where
  index : s.regs.get 23 = position i

structure Chosen (n j : Nat) (p : Pair) (d : Interval) (k : Side) (s : State) : Prop
    extends Stable n j p d s where
  index : s.regs.get 19 = k.index
  start : s.regs.get 16 = (p.get k).lo
  stop : s.regs.get 17 = (p.get k).hi

structure Inner (n j : Nat) (p : Pair) (d : Interval) (k : Side) (i : Option Side)
    (s : State) : Prop extends Stable n j p d s where
  outer : s.regs.get 23 = k.index
  buffered : Buffered s.mem (stack+216) (nested p d k)
  rightLo : s.regs.get 26 = (nested p d k).right.lo
  rightHi : s.regs.get 27 = (nested p d k).right.hi
  active : s.regs.get 22 = 1
  index : s.regs.get 8 = position i

def fallback (i : Option Side) (l : Side) := i.isNone && decide (l = .right)

def chosenPC (i : Option Side) (l : Side) := if fallback i l then backupPC else sendPC
def secondDest (i : Option Side) (found : Option Side) :=
  found.elim firstPC (chosenPC i)

structure Selected (n j : Nat) (p : Pair) (d : Interval) (k l : Side)
    (i : Option Side) (s : State) : Prop extends Stable n j p d s where
  outer : s.regs.get 23 = k.index
  buffered : Buffered s.mem (stack+216) (nested p d k)
  rightLo : s.regs.get 26 = (nested p d k).right.lo
  rightHi : s.regs.get 27 = (nested p d k).right.hi
  index : s.regs.get (if fallback i l then 21 else 8) = l.index
  start : s.regs.get (if fallback i l then 26 else 16) = (piece p d ⟨k,l⟩).lo
  stop : s.regs.get (if fallback i l then 27 else 17) = (piece p d ⟨k,l⟩).hi

structure Arguments (n j : Nat) (p : Pair) (d : Interval) (x : Item) (s : State) : Prop
    extends Inner n j p d x.outer (some x.inner) s where
  positive : (piece p d x).nonempty = true
  loArg : s.regs.get 11 = (piece p d x).lo
  hiArg : s.regs.get 16 = (piece p d x).hi
  resume : s.regs.get 15 = 1
  nextLo : Read imageBank s.mem (stack+120) 8 0
  nextHi : Read imageBank s.mem (stack+128) 8 0

def dest (x : Option Item) := if x.isSome then exitPC else Start.resumePC

structure Post (n j : Nat) (p : Pair) (d : Interval) (x : Option Item) (s t : State) : Prop where
  row : AtRow t.regs n j
  gp : t.regs.get 3 = s.regs.get 3
  edit : Edit s.mem t.mem
  args : ∀ k, x = some k → Arguments n j p d k t

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (n j : Nat) (p : Pair) (d : Interval) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry (dest (seek p d none)) sites s (Post n j p d (seek p d none) s)

end M0.Runtime.FrameAllocator.Iterator
