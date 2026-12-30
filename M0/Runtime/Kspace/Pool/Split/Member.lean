import M0.Runtime.Kspace.Pool.Split.Spec

/-! Membership consequences of returning all right halves to their lists. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m : Model} {a sp y : PAddr} {req i k : Nat} {s t : State}

theorem retained (a : PAddr) (req k : Nat) (hit : y ∈ m.heads i) :
    y ∈ (distribute a req k m).heads i := by
  induction k generalizing m with
  | zero => exact hit
  | succ k ih =>
    rw [distribute]
    split
    · apply ih
      by_cases eq : k = i
      · subst i; simp [Stock.insert,hit]
      simpa only [Stock.insert,eq,ite_false] using hit
    exact hit

theorem distributed (a : PAddr) (m : Model) (lo : req ≤ i) (hi : i < k) :
    right a i ∈ (distribute a req k m).heads i := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [distribute,ite_eq_left (show req ≤ k by omega)]
    by_cases eq : k = i
    · subst k
      exact retained _ _ _ (by simp [Stock.insert])
    exact ih _ (by omega)

end M0.Runtime.Kspace.Pool.Split
