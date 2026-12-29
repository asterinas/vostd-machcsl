import M0.Runtime.FrameAllocator.Find.Code
import M0.Runtime.FrameAllocator.Start.Spec
import M0.Runtime.Metadata.Mark.Select.Inputs

/-! Search any suffix of the published table for its first usable
region. The loop can exit without ever dereferencing the end pointer. -/
namespace M0.Runtime.FrameAllocator.Find
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize
open Iris

def findFrom (rs : List Region) (j : Nat) : Option Nat :=
  if h : j < rs.length then
    if rs[j].tag = 8 then some j
    else findFrom rs (j+1)
  else none
termination_by rs.length-j

def dest (idx : Option Nat) := if idx.isSome then hit else stop

structure Ready (rs : List Region) (j : Nat) (s : State) : Prop where
  regs : Registers s.regs rs.length
  ptr : s.regs.get 10 = Mark.cursor j
  table : Mark.Table rs s.mem
  bound : j ≤ rs.length

structure Post (rs : List Region) (j : Nat) (s t : State) : Prop where
  regs : Registers t.regs rs.length
  gp : t.regs.get 3 = s.regs.get 3
  mem : t.mem = s.mem
  found : ∀ i, findFrom rs j = some i → t.regs.get 25 = Mark.cursor (i+1)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (rs : List Region) (j : Nat) : Binary.Contract GF :=
  Segment.contract cpu entry (dest (findFrom rs j)) sites s (Post rs j s)

end M0.Runtime.FrameAllocator.Find
