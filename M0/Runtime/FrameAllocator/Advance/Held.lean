import M0.Runtime.FrameAllocator.Advance.Spec
import M0.Runtime.FrameAllocator.Resume.Carry
import M0.Runtime.FrameAllocator.Return.Link
import M0.Runtime.FrameAllocator.PushChunk.Returned
import M0.Runtime.FrameAllocator.ReturnAdd.Spec

/-! The callback can split an interval repeatedly. Retain the caller's
iterator and the saved ABI state throughout all insertions. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open M0.Rust.PostFdt
open Report (Word)
open Schedule (Job)
open Take (stack)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def Held (rs : List Region) (a : Arena) (low high : PAddr)
    (x : Job) (root callback : RegMap) (m : Memory) : Prop :=
  Ready rs a low high x root ⟨callback,m⟩

namespace Held

/-- The two read-only areas in this part of the callback. -/
def live (a : PAddr) (n : Nat) : Prop :=
  ((physical stack).toNat ≤ a.toNat ∧ a.toNat+n ≤ Caller.first.toNat+104) ∨ Mark.field a n

instance (a n) : Decidable (live a n) := by unfold live; infer_instance

def outside (a : PAddr) (n : Nat) : Prop :=
  (a.toNat+n ≤ (physical stack).toNat ∨ Caller.first.toNat+104 ≤ a.toNat) ∧
    (a.toNat+n ≤ Report.info.toNat ∨ earlyPA.toNat+1 ≤ a.toNat)

instance (a n) : Decidable (outside a n) := by unfold outside; infer_instance

theorem separate {v k a n} (h : live a n) (off : outside v k := by decide +kernel) :
    apart v k a n := by
  unfold apart
  unfold live Mark.field at h
  unfold outside at off
  omega

structure Stable (m t : Memory) : Prop extends Shape m t where
  keep : ∀ {a n v}, Word m a n v → live a n → Word t a n v

variable {rs : List Region} {a : Arena} {low high : PAddr} {x : Job}
    {root callback : RegMap} {s t : State} {m n u : Memory}

theorem Stable.trans (e : Stable m n) (f : Stable n u) : Stable m u :=
  ⟨e.toShape.trans f.toShape,fun old hit => f.keep (e.keep old hit) hit⟩

theorem Stable.writes {v k} (e : Writes m n v k) (off : outside v k := by decide +kernel) :
    Stable m n := ⟨e.toShape,fun old hit => e.keep old (separate hit off)⟩

theorem restore (held : Held rs a low high x root callback m)
    (stable : Stable m n) {r : RegMap}
    (same : ∀ k ∈ Resume.regs, r.get k = callback.get k) :
    Held rs a low high x root r n := by
  unfold Held at *
  have input := held.input
  have space : Walk.StackSpace n := fun slot => stable.has (input.space slot)
  have carry {v z : PAddr} (w : PadIntegral.Read imageBank m v 8 z)
      (hit : live (physical v) 8 := by decide +kernel) :
      PadIntegral.Read imageBank n v 8 z := ⟨w.1,stable.keep w.2 hit⟩
  refine ⟨⟨input.table.transport (fun old hit => stable.keep old (.inr hit)),space,
    ⟨carry input.cached.first,carry input.cached.cursor,carry input.cached.second,carry input.cached.last⟩,
    ⟨carry input.empty.lo,carry input.empty.hi⟩⟩,
    held.saved.transport (fun old lo hi => stable.keep old (.inl ⟨Nat.le_trans (by decide +kernel) lo,hi⟩)),
    held.stack,held.resume.keep same ?_ space⟩
  intro v z hit old
  exact stable.keep old (of_decide_eq_true (List.all_eq_true.mp
    (show ((stack+8)::Resume.slots).all (fun addr => decide (live (physical addr) 8)) = true
      from by decide +kernel) v hit))

theorem keep (held : Held rs a low high x root callback m)
    (stable : Stable m n) : Held rs a low high x root callback n :=
  held.restore stable fun _ _ => rfl

theorem returned {total : PAddr}
    (held : Held rs a low high x root callback s.mem)
    (e : PushChunk.Returned s t total) : Held rs a low high x root callback t.mem := by
  refine held.keep ⟨e.shape,?_⟩
  intro v j z old hit
  refine e.keep old (separate hit) (separate hit) (separate hit) (separate hit) ?_
  rcases hit with stack | table
  · exact Nat.le_trans stack.2 (by decide +kernel)
  exact Nat.le_trans table.2 (by decide +kernel)

theorem finish {total : PAddr} (held : Held rs a low high x root callback s.mem)
    (e : ReturnAdd.Post callback s t total) : Ready rs a low high x root t := by
  obtain ⟨_,publish,release⟩ := e.writes
  refine held.restore (r := t.regs) (.trans (.writes publish) (.writes release)) ?_
  intro k hk
  exact e.regs k (of_decide_eq_true (List.all_eq_true.mp
    (show Resume.regs.all (fun j => decide (j ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27])) = true
      from by decide) k hk))

end Held
end M0.Runtime.FrameAllocator.Advance
