import M0.Runtime.Kspace.Table.Replenish.Cycle.Model

/-! Keep the maximal prefix of complete refills before the first
uncovered request. The decision depends only on the two allocator
views, the stack depth and the boot configuration. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open Pool.Transfer.Pools (View)
set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def skip (y : View) : Nat → View
  | 0 => y
  | k+1 => skip (after y) k

variable {b : BootConfig} {d k i : Nat} {y : View}

theorem firstGap (no : check b d y k ≠ true) :
    let j := prefixLength b d y k
    j < k ∧ check b d y j = true ∧ ¬ Eligible b d (skip y j) := by
  induction k generalizing y with
  | zero => exact False.elim (no rfl)
  | succ k ih =>
    dsimp only
    by_cases h : Eligible b d y
    · rw [check_succ,decide_eq_true h,Bool.true_and] at no
      obtain ⟨short,valid,last⟩ := ih no
      rw [prefixLength,ite_eq_left h,check_succ,decide_eq_true h,Bool.true_and,skip]
      exact ⟨Nat.succ_lt_succ short,valid,last⟩
    rw [prefixLength,ite_eq_right h]
    exact ⟨Nat.zero_lt_succ _,rfl,h⟩

theorem gapIndex (short : k < rounds i) : i + 8*k < 512 := by
  unfold rounds at short
  omega

theorem Budget.shrink (room : Budget y (rounds i)) (short : k < rounds i) :
    Budget y (k+1) := by
  unfold Budget at *
  omega

end M0.Runtime.Kspace.Table.Replenish.Cycle
