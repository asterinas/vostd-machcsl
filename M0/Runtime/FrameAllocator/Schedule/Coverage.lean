import M0.Runtime.FrameAllocator.Schedule.Visits
import M0.Runtime.Metadata.Scan.Coverage

/-! Subtract both consumed prefixes. The resulting ordered visits
cover every byte of a usable row outside them, exactly once, even
when an exclusion is empty or intersects a row only partially. -/
namespace M0.Runtime.FrameAllocator
open MachCSL Metadata M0.Regions.Normalize
open Scan (Side Interval)

set_option maxHeartbeats 900000
set_option maxRecDepth 32768

variable {x d lo hi : Interval} {v : PAddr}

theorem Pair.covered {k : Side} (hit : ((cut x d).get k).contains v) :
    x.contains v ∧ ¬ d.contains v := by
  apply (difference x d v).mp
  cases k
  · exact .inl hit
  exact .inr hit

theorem Pair.inside (hit : x.contains v) (outside : ¬d.contains v) :
    ∃ k, ((cut x d).get k).contains v := by
  rcases (difference x d v).mpr ⟨hit,outside⟩ with first | second
  · exact ⟨.left,first⟩
  exact ⟨.right,second⟩

def Earlier (x y : Interval) : Prop := ∀ ⦃u v⦄, x.contains u → y.contains v → u < v

namespace Iterator

theorem coverage (x lo hi : Interval) (a : PAddr) :
    (∃ i ∈ visits (cut x lo) hi, (piece (cut x lo) hi i).contains a) ↔
      x.contains a ∧ ¬lo.contains a ∧ ¬hi.contains a := by
  constructor
  · rintro ⟨i,_,hit⟩
    obtain ⟨middle,second⟩ := Pair.covered (k := i.inner) (x := (cut x lo).get i.outer)
      (d := hi) hit
    obtain ⟨source,first⟩ := Pair.covered middle
    exact ⟨source,first,second⟩
  rintro ⟨source,first,second⟩
  obtain ⟨i,left⟩ := Pair.inside source first
  obtain ⟨j,right⟩ := Pair.inside left second
  exact ⟨⟨i,j⟩,(mem_visits ..).mpr ⟨Interval.nonempty_of_contains left,
    Interval.nonempty_of_contains right⟩,right⟩

theorem sorted (x lo hi : Interval) :
    (visits (cut x lo) hi).Pairwise fun i j =>
      Earlier (piece (cut x lo) hi i) (piece (cut x lo) hi j) := by
  have each (p : Pair) (k : Side) :
      (bySide p hi k).Pairwise fun i j => Earlier (piece p hi i) (piece p hi j) := by
    unfold bySide
    split
    · apply List.Pairwise.filter
      rw [List.pairwise_cons]
      refine ⟨?_,by simp⟩
      intro y hit
      obtain rfl := List.mem_singleton.mp hit
      exact fun {_ _} => separated (p.get k) hi _ _
    exact .nil
  apply List.pairwise_append.mpr
  refine ⟨each _ _,each _ _,?_⟩
  intro i first j second u v a b
  have left := (Pair.covered (k := i.inner) (x := (cut x lo).get i.outer) (d := hi) a).1
  have right := (Pair.covered (k := j.inner) (x := (cut x lo).get j.outer) (d := hi) b).1
  rw [((mem_bySide _ _ _).mp first).1] at left
  rw [((mem_bySide _ _ _).mp second).1] at right
  exact separated x lo u v left right

end Iterator

namespace Schedule

theorem chunk_coverage (lo hi : Interval) (j : Nat) (r : Region) (a : PAddr) :
    (∃ x ∈ chunk lo hi j r, (x.value lo hi).contains a) ↔
      r.tag = 8 ∧ (source r).contains a ∧ ¬lo.contains a ∧ ¬hi.contains a := by
  unfold chunk
  split
  · rename_i usable
    rw [and_iff_right usable,← Iterator.coverage]
    constructor
    · rintro ⟨x,mem,ok⟩
      obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
      exact ⟨i,hit,ok⟩
    rintro ⟨i,hit,ok⟩
    exact ⟨_,List.mem_map_of_mem hit,ok⟩
  rename_i unused
  simp only [unused,List.not_mem_nil,false_and,exists_false]

theorem collect_coverage (lo hi : Interval) (rs : List Region) (j : Nat) (a : PAddr) :
    (∃ x ∈ collect lo hi j rs, (x.value lo hi).contains a) ↔
      (∃ r ∈ rs, r.tag = 8 ∧ (source r).contains a) ∧ ¬lo.contains a ∧ ¬hi.contains a := by
  induction rs generalizing j with
  | nil => simp [collect]
  | cons r rs ih =>
    rw [collect]
    simp only [List.mem_append,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [chunk_coverage,ih]
    grind only

theorem coverage (lo hi : Interval) (rs : List Region) (a : PAddr) :
    (∃ x ∈ all lo hi rs, (x.value lo hi).contains a) ↔
      (∃ r ∈ rs, r.tag = 8 ∧ (source r).contains a) ∧ ¬lo.contains a ∧ ¬hi.contains a :=
  collect_coverage lo hi rs 0 a

theorem source_stop {r : Region} (small : r.stop < 2^64) :
    (source r).hi.toNat = r.stop := by
  change (r.start+r.size).toNat = _
  exact Nat.mod_eq_of_lt small

theorem ordered (lo hi : Interval) (rs : List Region) (j : Nat)
    (short : ∀ r ∈ rs, r.stop < 2^64)
    (order : rs.Pairwise fun r s => r.stop ≤ s.start.toNat) :
    (collect lo hi j rs).Pairwise fun x y => Earlier (x.value lo hi) (y.value lo hi) := by
  induction rs generalizing j with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨before,after⟩ := List.pairwise_cons.mp order
    obtain ⟨width,rest⟩ := List.forall_mem_cons.mp short
    rw [collect,List.pairwise_append]
    refine ⟨?_,ih _ rest after,?_⟩
    · unfold chunk
      split
      · rw [List.pairwise_map]
        exact Iterator.sorted (source r) lo hi
      exact .nil
    intro x left y right u v h k
    have last := ((chunk_coverage lo hi j r u).mp ⟨x,left,h⟩).2.1.2
    obtain ⟨⟨row,mem,_,first⟩,_⟩ := (collect_coverage lo hi rs (j+1) v).mp ⟨y,right,k⟩
    rw [BitVec.lt_def,source_stop width] at last
    exact Nat.lt_of_lt_of_le last (Nat.le_trans (before row mem) first.1)

end Schedule
end M0.Runtime.FrameAllocator
