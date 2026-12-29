import M0.Runtime.FrameAllocator.Advance.Code
import M0.Runtime.FrameAllocator.Sweep.Spec
import M0.Runtime.FrameAllocator.Resume.Spec
import M0.Runtime.FrameAllocator.Return.Spec

/-! The entry point follows add_free_memory. The caller supplies
its restored ABI registers and live stack cells. The output is
either the next interval or the original register file after the
final epilogue, including the metadata segment in s0 and s1. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize Iris
open Scan (Interval)
open Schedule (Job pair)

def dest (pick : Option Job) := if pick.isSome then Feed.Log.entry else Take.returnPC

structure Ready (rs : List Region) (a : Arena) (low high : PAddr)
    (x : Job) (r : RegMap) (s : State) : Prop where
  input : Inputs rs a low high s.mem
  saved : Take.Saved (Take.called r) s.mem
  stack : r.get 2 = KernelInit.linked.second
  resume : Resume.Ready rs.length x.index (pair (lower a low) x.region) (upper a high) x.item s

structure Post (n : Nat) (lo hi : Interval) (pick : Option Job)
    (r : RegMap) (s t : State) : Prop where
  gp : t.regs.get 3 = s.regs.get 3
  edit : Edit s.mem t.mem
  args : ∀ y, pick = some y → Sweep.Args n lo hi y t
  done : pick = none → ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27],
    t.regs.get k = (Take.called r).get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (n : Nat) (lo hi : Interval) (pick : Option Job)
    (r : RegMap) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry (dest pick) sites s (Post n lo hi pick r s)

end M0.Runtime.FrameAllocator.Advance
