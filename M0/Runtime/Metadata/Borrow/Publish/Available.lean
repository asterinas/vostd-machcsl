import M0.Runtime.Metadata.Borrow.Preserve
import M0.Runtime.Metadata.Borrow.Guard.Spec
import M0.Runtime.Metadata.Borrow.Acquire.Code

/-! The first publication initializes the doubleword after the tag.
Only its availability matters. It need not retain a particular value
through descriptor allocation, the borrow frame or the guard update. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Node (frame)

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m rest : Memory}
    {s t u out : State} {n k : Nat} {a : PAddr} {x : BitVec 32}

theorem EarlyBootPost.payloadAtResume (post : EarlyBootPost b r xs m)
    (released : Format.Console.Unlock.Post b ys m q rest) :
    Has (frame q ys rest).mem (Metadata.Borrow.Acquire.tagPA + 8) 8 := by
  apply hasInside (post.space.transport (t := (frame q ys rest).mem) released.shape).bss
  unfold View.Interval.inside
  decide +kernel

/-- If the new span covers the word we may use its contents. Otherwise
the original span still answers the access. -/
theorem Allocation.Has.prepend (read : Has m a k) (span : Span) : Has (span :: m) a k := by
  by_cases hit : span.covers a k = true
  · exact ⟨_,(head_word hit).mpr rfl⟩
  obtain ⟨v,old⟩ := read
  exact ⟨v,(cons_word hit).mpr old⟩

theorem Metadata.Descriptor.Through.available (done : Descriptor.Through b s xs t n)
    (read : Has s.mem a k) : Has t.mem a k := by
  obtain ⟨v,entry,init⟩ := done.execution
  apply init.has
  have ext : Has (Descriptor.extend b s xs).mem a k := read.prepend _
  rcases entry.writes with ⟨_,e⟩ | ⟨_,e⟩
  all_goals
    rw [e]
    exact (((ext.put _ _ _).put _ _ _).put _ _ _).put _ _ _

namespace Metadata.Borrow

theorem availableAfterGuard (read : Has s.mem a k)
    (done : Descriptor.Through b s xs t n) (called : Post t u) (updated : Guard.Post x u out) :
    Has out.mem a k :=
  updated.writes.has (called.shape.has (done.available read))

end Metadata.Borrow
end M0.Runtime
