import M0.Runtime.FrameAllocator.Begin.Code
import M0.Runtime.FrameAllocator.Start.Spec
import M0.Runtime.Metadata.Mark.Complete

/-! The published descriptors remain intact after the global early
allocator is emptied and its cursors have been moved to the stack. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early Allocation Borrow Pools

theorem Classified.keep {b : BootConfig} {c : Cursors} {s t : Memory}
    {atPA : PAddr} {len : Nat} (h : Classified b c s) (p : Plan b)
    (writes : Writes s t atPA len)
    (bound : atPA.toNat + len ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Classified b c t := by
  refine ⟨?_,h.usable,h.earlyFrames⟩
  intro a frame
  have prev := h.state frame
  cases eq : role b c a <;> rw [eq] at prev
  all_goals simp only [records] at prev ⊢
  all_goals exact prev.keep writes (frame.below p bound)

end M0.Runtime.Metadata.Mark

namespace M0.Runtime.FrameAllocator.Begin
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris M0.Regions.Normalize

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {s t u : State}

structure Ready (b : BootConfig) (c : Cursors) (s : State) : Prop where
  take : Take.Ready s b c.low.tail c.high.tail
  table : Mark.Table (layoutFor b).regions s.mem
  frames : Mark.Classified b c s.mem

structure Post (b : BootConfig) (c : Cursors) (s t : State) : Prop where
  frames : Mark.Classified b c t.mem
  trace : ∃ u, Take.Post s u b c.low.tail c.high.tail ∧
    Start.Ready (layoutFor b).regions u ∧ Start.Post (layoutFor b).regions u t

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Cursors) (s : State) : Binary.Contract GF where
  entry := Take.entry
  exitPC := Start.loopPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b c s t⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Begin
