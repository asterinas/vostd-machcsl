import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Spec

/-! A move at or below the original lock level which removes at
most one guard. If the next index wraps, the caller must justify
both the live guard and termination of the pop loop. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t : State} {base sp start : PAddr} {l g : Page}

def crosses (l g : Page) (start : PAddr) : Prop := l.tag ≠ g.tag ∧ Inside.index l start = 0

instance : Decidable (crosses l g start) := by unfold crosses; infer_instance

structure Ready (s : State) (base sp start : PAddr) (l g : Page) : Prop
    extends ReadyAt s base sp start l g where
  within : l.tag ≤ g.tag
  pop : crosses l g start → Boundary.ReadyAt s base sp start l g

def nextLevel (l g : Page) (start : PAddr) : Page :=
  if crosses l g start then Boundary.parent l else l

structure Post (s t : State) (base sp start : PAddr) (l g : Page) : Prop where
  trace : if crosses l g start then Boundary.PostAt s t base sp start l g
    else Inside.Post s t base sp start l

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp start : PAddr) (l g : Page) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := Boundary.rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t base sp start l g⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Forward.Advance
