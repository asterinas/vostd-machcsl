import M0.Runtime.FrameAllocator.Sweep.Code
import M0.Runtime.FrameAllocator.Iterator.Spec
import M0.Runtime.FrameAllocator.Schedule.Model

/-! A table suffix may include multiple fully consumed usable rows.
Search through all of them before submitting the first free interval.
An exhausted table branches directly to the register restore. -/
namespace M0.Runtime.FrameAllocator.Sweep
open MachCSL M0.Early M0.Regions.Normalize Metadata Metadata.Borrow Allocation Pools Iris
open Scan (Interval)
open Schedule (Job pair pending)

def dest (x : Option Job) := if x.isSome then Feed.Log.entry else Find.stop

def Args (n : Nat) (lo hi : Interval) (x : Job) (s : State) :=
  Iterator.Arguments n x.index (pair lo x.region) hi x.item s

structure Post (n : Nat) (lo hi : Interval) (pick : Option Job) (s t : State) : Prop where
  regs : Registers t.regs n
  edit : Edit s.mem t.mem
  gp : t.regs.get 3 = s.regs.get 3
  args : ∀ x, pick = some x → Args n lo hi x t

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (rs : List Region) (j : Nat) (lo hi : Interval) (s : State) : Binary.Contract GF :=
  let pick := (pending lo hi rs j).head?
  Segment.contract cpu entry (dest pick) sites s (Post rs.length lo hi pick s)

end M0.Runtime.FrameAllocator.Sweep
