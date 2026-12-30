import M0.Runtime.Allocation.Memory

/-! A shorter load at the start of a whole word reads exactly its low
bits. Whole rules out a partially overlapping span earlier in the list. -/
namespace M0.Runtime.Allocation
open MachCSL M0.Early M0.Runtime.Report

set_option maxHeartbeats 1400000

theorem Whole.low {a : PAddr} {m : Memory} {k n : Nat} {x : BitVec (8*n)}
    (whole : Whole a n m) (h : Word m a n x) (positive : 0 < k) (le : k ≤ n) :
    Word m a k (x.extractLsb' 0 (8*k)) := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    by_cases hit : s.covers a k = true
    · have first : s.covers a 1 = true := by
        simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit ⊢
        omega
      have word := (head_word (whole s List.mem_cons_self first)).mp h
      apply (head_word hit).mpr
      apply read_word
      intro j hj
      have hv := nth_read s.bytes (s.offset a) n j (by omega)
      change nthByte (s.read a n) j = _ at hv
      rw [word] at hv
      rw [← hv]
      simp only [nthByte,BitVec.extractLsb'_extractLsb'_of_le (by omega : 8*j + 8 ≤ 8*k)]
    have skip : s.covers a n ≠ true := by
      intro full
      apply hit
      simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at full ⊢
      omega
    exact (cons_word hit).mpr (ih (fun t ht => whole _ (List.mem_cons_of_mem _ ht))
      ((cons_word skip).mp h))

end M0.Runtime.Allocation
