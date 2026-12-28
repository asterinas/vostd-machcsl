import M0.Runtime.Geometry.Search.Model

/-! Correctness of the selected endpoint, independently of how the
rows are arranged. Arithmetic on the source endpoints is non-wrapping. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def cuts : List Region → List Nat
  | [] => []
  | a :: rs => a.start.toNat :: a.stop :: cuts rs

structure NextCut (x : Nat) (zs : List Nat) (z : Nat) : Prop where
  progress : x < z
  member : z ∈ zs
  least : ∀ y ∈ zs, x < y → z ≤ y

theorem stop_nat {a : Region} (fit : a.stop < 2^64) :
    (a.start + a.size).toNat = a.stop := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt fit

private theorem one {a : Region} {x : Addr} (fit : a.stop < 2^64)
    (ok : future x a = true) :
    NextCut x.toNat [a.start.toNat,a.stop] (endpoint x a).toNat := by
  have le : a.start.toNat ≤ a.stop := Nat.le_add_right ..
  simp only [future,Bool.or_eq_true,BitVec.ult_iff_toNat_lt,stop_nat fit] at ok
  simp only [endpoint,BitVec.ult_iff_toNat_lt,stop_nat fit]
  split
  · refine ⟨by omega,by simp,?_⟩
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    omega
  · rw [ite_eq_left (by omega),stop_nat fit]
    refine ⟨by omega,by simp,?_⟩
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    omega

private theorem update {a : Region} {x acc : Addr} (fit : a.stop < 2^64)
    (hx : x.toNat < acc.toNat) :
    NextCut x.toNat [acc.toNat,a.start.toNat,a.stop] ((boundFold x 0).update acc a).toNat := by
  by_cases h : future x a = true
  · obtain ⟨above,mem,least⟩ := one fit h
    dsimp only [boundFold]
    split
    · rename_i lt
      refine ⟨hx,by simp,?_⟩
      intro y hy hyx
      obtain eq | tail := List.mem_cons.mp hy
      · omega
      · rw [BitVec.ult_iff_toNat_lt] at lt
        exact Nat.le_trans (Nat.le_of_lt lt) (least y tail hyx)
    · rename_i ge
      refine ⟨above,List.mem_cons_of_mem _ mem,?_⟩
      intro y hy hyx
      obtain eq | tail := List.mem_cons.mp hy
      · rw [BitVec.ult_iff_toNat_lt] at ge; omega
      · exact least y tail hyx
  · have bad : ¬ x.toNat < a.start.toNat ∧ ¬ x.toNat < a.stop := by
      simpa only [future,Bool.or_eq_true,BitVec.ult_iff_toNat_lt,stop_nat fit,not_or] using h
    have eq : ((boundFold x 0).update acc a).toNat = acc.toNat := by
      dsimp only [boundFold,endpoint]
      simp only [BitVec.ult_iff_toNat_lt,stop_nat fit,ite_eq_right bad.1,ite_eq_right bad.2]
      split
      · rfl
      · rename_i ge
        rw [BitVec.toNat_allOnes] at ge ⊢
        have := acc.isLt
        omega
    rw [eq]
    refine ⟨hx,by simp,?_⟩
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    omega

private theorem NextCut.join {x y z : Nat} {xs ys : List Nat}
    (first : NextCut x xs y) (rest : NextCut x (y :: ys) z) : NextCut x (xs ++ ys) z := by
  refine ⟨rest.progress,?_,?_⟩
  · apply List.mem_append.mpr
    rcases List.mem_cons.mp rest.member with eq | m
    · exact .inl (eq.symm ▸ first.member)
    · exact .inr m
  · intro n hn gt
    rcases List.mem_append.mp hn with l | r
    · exact Nat.le_trans (rest.least _ (by simp) first.progress) (first.least n l gt)
    · exact rest.least n (List.mem_cons_of_mem _ r) gt

private theorem suffix {rs : List Region} (fits : ∀ a ∈ rs, a.stop < 2^64)
    {x acc : Addr} (hx : x.toNat < acc.toNat) :
    NextCut x.toNat (acc.toNat :: cuts rs) (rs.foldl (boundFold x 0).update acc).toNat := by
  induction rs generalizing acc with
  | nil => exact ⟨hx,by simp,by simp [cuts]⟩
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.forall_mem_cons.mp fits
    have start := update ha hx
    exact start.join (ih hr start.progress)

theorem bound_correct {rs : List Region} (fits : ∀ a ∈ rs, a.stop < 2^64)
    {x : Addr} (has : rs.any (future x) = true) :
    NextCut x.toNat (cuts rs) (boundResult x rs).toNat := by
  induction rs with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.forall_mem_cons.mp fits
    rw [boundResult,cuts]
    split
    · rename_i h
      have start := one ha h
      exact start.join (suffix hr start.progress)
    · rename_i h
      obtain ⟨lt,mem,least⟩ := ih hr (by simpa only [List.any_cons,Bool.or_eq_true,h,Bool.false_eq_true,false_or] using has)
      refine ⟨lt,by simp [mem],?_⟩
      intro y hy hyx
      apply least y _ hyx
      simp only [future,Bool.or_eq_true,BitVec.ult_iff_toNat_lt,stop_nat ha] at h
      rcases List.mem_cons.mp hy with e | tail
      · omega
      rcases List.mem_cons.mp tail with e | m
      · omega
      exact m

end Search
end M0.Runtime.Geometry.Normalize
