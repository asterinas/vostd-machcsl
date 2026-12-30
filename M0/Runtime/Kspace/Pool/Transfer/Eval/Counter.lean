import M0.Runtime.Kspace.Pool.Transfer.Eval.Result
import M0.Runtime.Kspace.Pool.Transfer.Eval.Bounds

/-! Each global split can allocate at most 32 list IDs. Each local
insert can allocate one. Even if a miss recurses twice per level,
the first transfer leaves room for another ordinary request. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {x y : View} {a : PAddr} {k : Nat}

theorem sent_source (n : Nat) (same : x.g.source = x.l.source) :
    (send x a n).g.source.toNat ≤ x.g.source.toNat + n := by
  induction n generalizing x a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [send]
    have bound := ih (x := credit x a 17) (a := a + Buddy.size 17) rfl
    have step : (credit x a 17).g.source.toNat ≤ x.g.source.toNat + 1 := by
      rw [same]
      exact insert_source x.l a 17
    omega

theorem execute_source (x : View) (k : Nat) (small : k < 32)
    (room : x.g.source.toNat + 33 * 2^k ≤ 2^63-1) :
    (execute x k).g.source.toNat ≤ x.g.source.toNat + 33 * 2^k := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    have pos := Nat.two_pow_pos k
    rw [execute]
    by_cases hit : Serve.granted x.g k
    · rw [ite_eq_left hit]
      have cap : GlobalSearch.selected x.g k < 32 := hit
      have bound : (after x k).g.source.toNat ≤ x.g.source.toNat + 32 :=
        Nat.le_trans (current_source x.g k (by omega)) (by omega)
      split
      · have step := insert_source (after x k).l (Serve.block x.g k) k
        change (Stock.insert (after x k).l (Serve.block x.g k) k).source.toNat ≤ _
        exact Nat.le_trans step (by
          have eq : (after x k).l.source = (after x k).g.source := rfl
          rw [eq]
          omega)
      have limit : 2^(k-17) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      apply Nat.le_trans (sent_source _ rfl)
      omega
    have same : (after x k).g = x.g := by
      change Serve.current _ _ = _
      rw [Serve.current,ite_eq_right hit]
    rw [ite_eq_right hit]
    split
    · rw [same]; omega
    have less : k-1 < k := by omega
    have pow : 2^k = 2^(k-1) * 2 := by
      rw [← Nat.pow_succ,show (k-1).succ = k by omega]
    have left := ih (k-1) less (after x k) (by omega) (by rw [same]; omega)
    rw [same] at left
    exact Nat.le_trans (ih (k-1) less (execute (after x k) (k-1)) (by omega) (by omega)) (by omega)

end M0.Runtime.Kspace.Pool.Transfer.Pools
