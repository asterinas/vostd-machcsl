import M0.Runtime.Geometry.Search.Endpoint

/-! Construct a complete successful sweep directly from an encoded
input table. Its capacity bound counts distinct future cuts, so coincident
endpoints and overlapping reservations do not consume extra slots. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def pending (rs : List Region) (x top : Nat) :=
  (cuts rs).eraseDups.filter fun y => decide (x < y ∧ y ≤ top)

def planFrom (rs : List Region) (top : Nat) : Nat → Nat → List Interval
  | 0, _ => []
  | fuel+1, x =>
    let a := discover rs x
    a :: if a.hi < top then planFrom rs top fuel a.hi else []

def plan (rs : List Region) (top : Nat) :=
  planFrom rs top (pending rs 0 top).length 0

theorem cut_fits {rs : List Region} (fits : ∀ a ∈ rs, a.stop < 2^64)
    {top : Nat} (endpt : top ∈ cuts rs) : top < 2^64 := by
  induction rs with
  | nil => simp [cuts] at endpt
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.forall_mem_cons.mp fits
    simp only [cuts,List.mem_cons] at endpt
    rcases endpt with e | e | m
    · exact e.symm ▸ a.start.isLt
    · exact e.symm ▸ ha
    · exact ih hr m

theorem future_exists {rs : List Region} (fits : ∀ a ∈ rs, a.stop < 2^64)
    {top x : Nat} (endpt : top ∈ cuts rs) (pos : x < top) :
    rs.any (future (word x)) = true := by
  have hi := cut_fits fits endpt
  have hx : (word x).toNat = x := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  induction rs with
  | nil => simp [cuts] at endpt
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.forall_mem_cons.mp fits
    rw [List.any_cons,Bool.or_eq_true]
    simp only [cuts,List.mem_cons] at endpt
    by_cases m : top ∈ cuts rest
    · exact .inr (ih hr m)
    · left
      rw [future,Bool.or_eq_true,BitVec.ult_iff_toNat_lt,BitVec.ult_iff_toNat_lt,hx,stop_nat ha]
      rcases endpt with e | e | e
      · exact .inl (e ▸ pos)
      · exact .inr (e ▸ pos)
      · contradiction

theorem discover_next {rs : List Region} (fits : ∀ a ∈ rs, a.stop < 2^64)
    {top x : Nat} (endpt : top ∈ cuts rs) (pos : x < top) :
    NextCut x (cuts rs) (discover rs x).hi := by
  have hi := cut_fits fits endpt
  have h := bound_correct fits (future_exists fits endpt pos)
  rw [show (word x).toNat = x by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]] at h
  exact h

theorem pending_step {rs : List Region} {x z top : Nat} (cut : NextCut x (cuts rs) z)
    (le : z ≤ top) : (pending rs z top).length + 1 = (pending rs x top).length := by
  have lt := cut.progress
  have present : z ∈ pending rs x top :=
    List.mem_filter.mpr ⟨List.mem_eraseDups.mpr cut.member,decide_eq_true ⟨lt,le⟩⟩
  have unique : (pending rs x top).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_eraseDups
  have eq : pending rs z top = (pending rs x top).erase z := by
    rw [unique.erase_eq_filter,pending,pending,List.filter_filter]
    apply List.filter_congr
    intro y hy
    have atLeast := cut.least y (List.mem_eraseDups.mp hy)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_iff,bne_iff_ne]
    omega
  rw [eq,List.length_erase_of_mem present]
  have := List.length_pos_of_mem present
  omega

theorem shorter {rs : List Region} {x z top : Nat} (cut : NextCut x (cuts rs) z)
    (le : z ≤ top) : (pending rs z top).length < (pending rs x top).length :=
  Nat.le_of_eq (pending_step cut le)

private theorem build {rs : List Region} {dst : Bytes} {top : Nat}
    (rows : Rows dst 0 rs) (cap : rs.length ≤ 512) (fits : ∀ a ∈ rs, a.stop < 2^64)
    (endpt : top ∈ cuts rs) {x fuel : Nat} (positive : x < top)
    (room : (pending rs x top).length ≤ fuel) :
    Sweep rs.length dst top x (planFrom rs top fuel x) ∧
    (planFrom rs top fuel x).length ≤ fuel := by
  induction fuel generalizing x with
  | zero =>
    have h : top ∈ pending rs x top :=
      List.mem_filter.mpr ⟨List.mem_eraseDups.mpr endpt,decide_eq_true ⟨positive,Nat.le_refl _⟩⟩
    have := List.length_pos_of_mem h
    omega
  | succ fuel ih =>
    have cut := discover_next fits endpt positive
    have bound := cut.least top endpt positive
    have ok := discover_valid rows cap (future_exists fits endpt positive)
    rw [planFrom]
    dsimp only
    by_cases lt : (discover rs x).hi < top
    · have dec := shorter cut bound
      obtain ⟨tail,count⟩ := ih lt (by omega)
      rw [ite_eq_left lt,List.length_cons]
      exact ⟨.more ok cut.progress lt tail,Nat.succ_le_succ count⟩
    · rw [ite_eq_right lt,List.length_singleton]
      exact ⟨.last ok cut.progress (by omega),by omega⟩

theorem sweep {rs : List Region} {dst : Bytes} {top : Nat}
    (rows : Rows dst 0 rs) (cap : rs.length ≤ 512) (fits : ∀ a ∈ rs, a.stop < 2^64)
    (positive : 0 < top) (endpt : top ∈ cuts rs) (room : (pending rs 0 top).length ≤ 512) :
    Sweep rs.length dst top 0 (plan rs top) ∧ (plan rs top).length ≤ 512 := by
  obtain ⟨path,count⟩ := build rows cap fits endpt positive (Nat.le_refl _)
  exact ⟨path,Nat.le_trans count room⟩

end Search
end M0.Runtime.Geometry.Normalize
