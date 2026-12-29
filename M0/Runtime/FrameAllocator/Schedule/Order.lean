import M0.Runtime.FrameAllocator.Schedule.Visits
import M0.Runtime.FrameAllocator.Find.Link

/-! The table search skips exactly the non-usable rows. Each call
belongs to one concrete array slot. When its last interval is used
the next search starts one row later. -/
namespace M0.Runtime.FrameAllocator.Schedule
open MachCSL Metadata M0.Regions.Normalize
open Scan (Interval)

variable {lo hi : Interval} {rs : List Region} {i j : Nat} {x : Job} {xs : List Job}

theorem pending_cons (lo hi : Interval) (lt : j < rs.length) :
    pending lo hi rs j = chunk lo hi j rs[j] ++ pending lo hi rs (j+1) := by
  rw [pending,List.drop_eq_getElem_cons lt,collect]
  rfl

theorem pending_nil (lo hi : Interval) (endp : rs.length ≤ j) : pending lo hi rs j = [] := by
  rw [pending,List.drop_eq_nil_of_le endp,collect]

private theorem skip (lo hi : Interval) {j : Nat} (le : j ≤ i) (bound : i ≤ rs.length)
    (other : ∀ k (_ : j ≤ k) (lt : k < i), (rs[k]'(Nat.lt_of_lt_of_le lt bound)).tag ≠ 8) :
    pending lo hi rs j = pending lo hi rs i := by
  by_cases lt : j < i
  · rw [pending_cons lo hi (Nat.lt_of_lt_of_le lt bound),chunk,
      ite_eq_right (other j (Nat.le_refl _) lt),List.nil_append]
    exact skip lo hi (j := j+1) lt bound (fun k lower => other k (Nat.le_trans (by omega) lower))
  rw [Nat.le_antisymm le (Nat.le_of_not_lt lt)]
termination_by i-j

theorem miss (lo hi : Interval) (endp : j ≤ rs.length) (none : Find.findFrom rs j = .none) :
    pending lo hi rs j = [] :=
  (skip lo hi endp (Nat.le_refl _) (Find.exhausted none)).trans (pending_nil lo hi (Nat.le_refl _))

theorem hit (lo hi : Interval) (found : Find.findFrom rs j = some i) (lt : i < rs.length) :
    pending lo hi rs j = (Iterator.visits (pair lo rs[i]) hi).map (Job.mk i rs[i]) ++
      pending lo hi rs (i+1) := by
  obtain ⟨le,_,tag,skipped⟩ := Find.found found
  rw [skip lo hi le (Nat.le_of_lt lt) skipped,pending_cons lo hi lt,chunk,ite_eq_left tag]

private theorem splitMapped {α β : Type} {f : α → β} {us : List α} {vs : List β} {y ys}
    (suf : (y::ys) <:+ us.map f ++ vs) :
    (∃ z zs, (z::zs) <:+ us ∧ y = f z ∧ ys = zs.map f ++ vs) ∨ (y::ys) <:+ vs := by
  induction us with
  | nil => exact .inr suf
  | cons u us ih =>
    rw [List.map_cons,List.cons_append,List.suffix_cons_iff] at suf
    rcases suf with eq | later
    · cases eq
      exact .inl ⟨u,us,List.suffix_rfl,rfl,rfl⟩
    rcases ih later with ⟨z,zs,rest,rfl,rfl⟩ | tail
    · exact .inl ⟨z,zs,rest.trans (List.suffix_cons _ _),rfl,rfl⟩
    exact .inr tail

theorem locate {j : Nat} (suf : (x::xs) <:+ pending lo hi rs j) :
    j ≤ x.index ∧ ∃ h : x.index < rs.length, rs[x.index] = x.region ∧ x.region.tag = 8 ∧
      ∃ more, (x.item::more) <:+ Iterator.visits (pair lo x.region) hi ∧
        xs = more.map (Job.mk x.index x.region) ++ pending lo hi rs (x.index+1) := by
  by_cases lt : j < rs.length
  · have rest (later : (x::xs) <:+ pending lo hi rs (j+1)) :
        j ≤ x.index ∧ ∃ h : x.index < rs.length, rs[x.index] = x.region ∧ x.region.tag = 8 ∧
          ∃ more, (x.item::more) <:+ Iterator.visits (pair lo x.region) hi ∧
            xs = more.map (Job.mk x.index x.region) ++ pending lo hi rs (x.index+1) := by
      obtain ⟨after,atRow⟩ := locate (j := j+1) later
      exact ⟨Nat.le_trans (Nat.le_succ _) after,atRow⟩
    rw [pending_cons lo hi lt,chunk] at suf
    split at suf
    · rename_i tag
      rcases splitMapped suf with ⟨z,zs,part,rfl,rfl⟩ | later
      · exact ⟨Nat.le_refl j,lt,rfl,tag,zs,part,rfl⟩
      exact rest later
    exact rest suf
  rw [pending_nil lo hi (Nat.le_of_not_lt lt)] at suf
  have := suf.length_le
  simp at this
termination_by rs.length-j

theorem following_eq (suf : (x::xs) <:+ all lo hi rs) : following lo hi rs x = xs.head? := by
  obtain ⟨_,_,_,_,more,part,rfl⟩ := locate suf
  rw [following,Iterator.successor_eq _ _ part,List.head?_append,List.head?_map]

end M0.Runtime.FrameAllocator.Schedule
