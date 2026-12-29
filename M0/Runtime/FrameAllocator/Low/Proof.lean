import M0.Runtime.FrameAllocator.Low.Save

/-! Compose both comparisons and the complete iterator spill.
The same postcondition covers all orders and empty ranges. -/
namespace M0.Runtime.FrameAllocator.Low
open MachCSL M0.Early Metadata M0.Regions.Normalize
open Scan (Interval)

variable {n j : Nat} {s : State} {x : Region} {d : Interval}

theorem run (h : Ready n j x d s) :
    ∃ t, Route sites entry s exitPC t ∧ Post n j (cut (source x) d) s t := by
  obtain ⟨u,pre,stage,mem,gp⟩ := prepare h
  obtain ⟨v,cmp,limits,mem',gp'⟩ := bound stage
  have stack : Borrow.Walk.StackSpace s.mem := h.space
  rw [← mem,← mem'] at stack
  have result := afterSend limits stack
  have edited {m u v : Memory} (e : u = v) (w : Scratch u m) : Scratch v m := e ▸ w
  exact ⟨_,(pre.append cmp).append (Route.exactRun (send limits stack)),result.toPositioned,
    result.gp.trans (gp'.trans gp),edited (mem'.trans mem) result.scratch⟩

end M0.Runtime.FrameAllocator.Low
