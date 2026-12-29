import M0.Runtime.FrameAllocator.Lists.Coverage
import M0.Runtime.FrameAllocator.Chunk.Sequence.Spec

/-! Compute the exact list state from the interval alone. The proof
follows the recorded machine executions and removes the existential
choice of final list contents from the caller's view. -/
namespace M0.Runtime.FrameAllocator.Chunk.Sequence
open MachCSL M0.Early Lists

variable {b : BootConfig} {r : RegMap} {lo bytes stop : PAddr} {model final : Model}
    {m n : Memory} {s t : State}

theorem Trace.model_eq (h : Trace b lo bytes model final m n) : final = model.feed lo bytes := by
  induction h with
  | last range _ done => rw [Model.feed_step _ range,done,Model.feed_zero]
  | step range _ _ _ ih => rw [Model.feed_step _ range,← ih]

theorem Trace.range (h : Trace b lo bytes model final m n) : Buddy.Range lo bytes := by
  cases h with
  | last range _ _ => exact range
  | step range _ _ _ => exact range

theorem Trace.stored (h : Trace b lo bytes model final m n) : Stored b n (model.feed lo bytes) := by
  rw [← h.model_eq]
  induction h with
  | last _ push _ => exact push.lists
  | step _ _ _ _ ih => exact ih

namespace Post
variable (h : Post b r lo bytes stop model s t)
include h

theorem computed : Trace b lo bytes model (model.feed lo bytes) s.mem t.mem ∧
    Prefix (model.feed lo bytes) stop stop ∧ (model.feed lo bytes).amount = model.amount+bytes := by
  obtain ⟨_,trace,_,prior,amount⟩ := h.trace
  rw [← trace.model_eq]
  exact ⟨trace,prior,amount⟩

theorem lists : Stored b t.mem (model.feed lo bytes) := h.computed.1.stored

theorem prior : Prefix (model.feed lo bytes) stop stop := h.computed.2.1

theorem amount : (model.feed lo bytes).amount = model.amount + bytes := h.computed.2.2

end Post
end M0.Runtime.FrameAllocator.Chunk.Sequence
