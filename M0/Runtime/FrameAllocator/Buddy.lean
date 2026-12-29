import M0.Runtime.Metadata.Borrow.Cells
import M0.Runtime.Allocation.Space

/-! The linked size and global pool initially lie in cleared BSS.
No field may span the gap between two distinct ELF objects. -/
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL M0.Early Allocation Metadata.Borrow
open Report (Word)

def inside (a : PAddr) (n : Nat) (size : PAddr := buddySizePA) (pool : PAddr := buddyLockPA) :=
  0 < n ∧ ((size.toNat ≤ a.toNat ∧ a.toNat+n ≤ size.toNat+8) ∨
    (pool.toNat ≤ a.toNat ∧ a.toNat+n ≤ pool.toNat + buddyPoolBytes))

instance (a size pool : PAddr) (n : Nat) : Decidable (inside a n size pool) := by
  unfold inside; infer_instance

def Clear (m : Memory) : Prop := ∀ {a n}, inside a n → Word m a n 0

variable {m t : Memory} {a p : PAddr} {n k : Nat}

theorem inside.apart {size pool : PAddr} (hit : inside a n size pool)
    (count : M0.apart p k size 8 := by decide +kernel)
    (lock : M0.apart p k pool buddyPoolBytes := by decide +kernel) :
    M0.apart p k a n := by
  unfold inside at hit
  unfold M0.apart at *
  omega

theorem Clear.move (h : Clear m)
    (keep : ∀ {a k}, inside a k → Word m a k 0 → Word t a k 0) : Clear t :=
  fun hit => keep hit (h hit)

/-- Obtain a subword of a zero interval. Separation prevents an
earlier span from shadowing the smaller read. -/
theorem zero (sep : View.separated m) (old : Word m a n 0)
    (pos : 0 < k) (lo : a.toNat ≤ p.toNat) (hi : p.toNat + k ≤ a.toNat + n) :
    Word m p k 0 := by
  induction m with
  | nil => contradiction
  | cons s m ih =>
    by_cases full : s.covers a n = true
    · have bounds := View.inside_iff.mpr full
      simp only [View.Interval.inside,View.area] at bounds
      have part : s.covers p k = true := by
        simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]
        omega
      apply (head_word part).mpr
      have value := (head_word full).mp old
      apply read_word
      intro j hj
      have atByte := nth_read s.bytes (s.offset a) n (p.toNat-a.toNat+j) (by omega)
      change nthByte (s.read a n) _ = _ at atByte
      rw [value] at atByte
      have offset : s.offset p+j = s.offset a+(p.toNat-a.toNat+j) := by
        unfold Span.offset
        omega
      rw [offset,← atByte]
      simp [nthByte]
    obtain ⟨away,within⟩ := View.separated_cons.mp sep
    have tail := (cons_word full).mp old
    have miss : s.covers p k ≠ true := by
      obtain ⟨q,hq,span⟩ := View.required tail
      obtain ⟨other,mem,rfl⟩ := List.mem_map.mp hq
      have disjoint := away _ mem
      intro hit
      have here := View.inside_iff.mpr hit
      simp only [View.Interval.inside,View.Interval.apart] at here disjoint span
      omega
    exact (cons_word miss).mpr (ih within tail)

theorem clearAt {size pool : PAddr} (sep : View.separated m)
    (count : Word m size 8 0) (lists : Word m pool buddyPoolBytes 0) :
    ∀ {a n}, inside a n size pool → Word m a n 0 := by
  rintro a n ⟨pos,⟨lo,hi⟩ | ⟨lo,hi⟩⟩
  · exact zero sep count pos lo hi
  exact zero sep lists pos lo hi

theorem initial (sep : View.separated m) (cells : FirstCells m) : Clear m :=
  fun hit => clearAt sep cells.size cells.buddy hit

end M0.Runtime.FrameAllocator.Buddy
