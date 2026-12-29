import M0.Runtime.Geometry.Search.Sweep

/-! One ELF check covers every source-table order and number of passes.
The jump at +0x25e would handle a scan with no future endpoint. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def window : List Site :=
  (rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [144]), (rv_pc% KA.normalizeRegions [207])]) ++
  (rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [208]), (rv_pc% KA.normalizeRegions [260])])

private def tags := normalizeRegions_at144 ++ normalizeRegions_at146 ++ normalizeRegions_at151 ++ normalizeRegions_at155 ++ normalizeRegions_at159 ++ normalizeRegions_at162 ++ normalizeRegions_at164 ++ normalizeRegions_at176 ++ normalizeRegions_at178 ++ normalizeRegions_at191

private def bounds := normalizeRegions_at193 ++ normalizeRegions_at202 ++ skipBound ++ normalizeRegions_at208 ++ normalizeRegions_at209 ++ normalizeRegions_at210 ++ normalizeRegions_at211 ++ normalizeRegions_at223 ++
  normalizeRegions_at225 ++ normalizeRegions_at230 ++ normalizeRegions_at236 ++ normalizeRegions_at237 ++ normalizeRegions_at244

private theorem layout : window = tags ++ (bounds ++ push) := by kernel_rfl

private theorem Fold.subset {α : Type} {f : Fold α} {code : List Site}
    (h : ∀ acc a, f.ops acc a ⊆ code) (acc : α) (rs : List Region) :
    f.trace acc rs ⊆ code := by
  induction rs generalizing acc with
  | nil => exact List.nil_subset _
  | cons a rest ih =>
    rw [Fold.trace,List.append_subset]
    exact ⟨h acc a,ih _⟩

private theorem tag_subset (x : Addr) (acc : BitVec 8) (rs : List Region) :
    (tagFold x).trace acc rs ⊆ tags := by
  apply Fold.subset
  intro v a i hi
  dsimp only [tagFold,tagOps] at hi
  split at hi <;> simp only [tags,List.mem_append,List.not_mem_nil] at hi ⊢ <;> grind only

private theorem bound_subset (x : Addr) (tag : BitVec 8) (acc : Addr) (rs : List Region) :
    (boundFold x tag).trace acc rs ⊆ bounds := by
  apply Fold.subset
  intro v a i hi
  dsimp only [boundFold] at hi
  generalize past x a = p at hi
  generalize v.ult (endpoint x a) = keep at hi
  cases p <;> cases keep
  · change i ∈ normalizeRegions_at225 ++ (normalizeRegions_at230 ++ ((normalizeRegions_at236 ++ normalizeRegions_at244) ++ normalizeRegions_at223)) at hi
    simp only [bounds,List.mem_append] at hi ⊢; grind only
  · change i ∈ normalizeRegions_at225 ++ (normalizeRegions_at230 ++ normalizeRegions_at223) at hi
    simp only [bounds,List.mem_append] at hi ⊢; grind only
  · change i ∈ normalizeRegions_at225 ++ (normalizeRegions_at237 ++ (normalizeRegions_at244 ++ normalizeRegions_at223)) at hi
    simp only [bounds,List.mem_append] at hi ⊢; grind only
  · change i ∈ normalizeRegions_at225 ++ (normalizeRegions_at237 ++ normalizeRegions_at223) at hi
    simp only [bounds,List.mem_append] at hi ⊢; grind only

private theorem tag_mem (x : Addr) (rs : List Region) : tagTrace x rs ⊆ tags := by
  induction rs with
  | nil => exact List.nil_subset _
  | cons a rest ih =>
    rw [tagTrace,List.append_subset]
    constructor
    · intro i hi
      unfold probeTag at hi
      split at hi <;> simp only [tags,List.mem_append,List.not_mem_nil] at hi ⊢ <;> grind only
    split
    · rw [List.append_subset,List.append_subset]
      refine ⟨?_,?_,tag_subset ..⟩
      · intro i hi
        simp only [tags,List.mem_append]; grind only
      · split
        · exact List.nil_subset _
        intro i hi
        simp only [tags,List.mem_append]; grind only
    · rw [List.append_subset]
      refine ⟨?_,ih⟩
      intro i hi
      simp only [tags,List.mem_append]; grind only

private theorem bound_mem (x : Addr) (tag : BitVec 8) (rs : List Region) :
    boundTrace x tag rs ⊆ bounds := by
  induction rs with
  | nil => exact List.nil_subset _
  | cons a rest ih =>
    rw [boundTrace,List.append_subset]
    constructor
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · have := List.mem_of_mem_drop h
        simp only [bounds,List.mem_append]; grind only
      · split at h
        · contradiction
        · simp only [bounds,List.mem_append]
          grind only
    split
    · rw [List.append_subset,List.append_subset,List.append_subset]
      refine ⟨?_,?_,?_,bound_subset ..⟩
      · intro i hi
        unfold selectBound at hi
        split at hi <;> simp only [bounds,List.mem_append,List.not_mem_nil] at hi ⊢ <;> grind only
      · intro i hi
        simp only [bounds,List.mem_append]; grind only
      · split
        · exact List.nil_subset _
        intro i hi
        simp only [bounds,List.mem_append]; grind only
    · rw [List.append_subset]
      refine ⟨?_,ih⟩
      intro i hi
      simp only [bounds,List.mem_append]; grind only

theorem discover_mem (rs : List Region) (x : Nat) :
    (discover rs x).code ++ push ⊆ window := by
  have ht : tagCode (word x) rs ⊆ tags := by
    rw [tagCode,List.append_subset]
    refine ⟨?_,tag_mem ..⟩
    intro i hi
    simp only [tags,List.mem_append] at hi ⊢; grind only
  have hb (tag : BitVec 8) : boundCode (word x) tag rs ⊆ bounds := by
    rw [boundCode,List.append_subset]
    refine ⟨?_,bound_mem ..⟩
    intro i hi
    have := List.mem_of_mem_take hi
    simp only [bounds,List.mem_append]; grind only
  intro i hi
  rw [layout]
  rcases List.mem_append.mp hi with h | h
  · rcases List.mem_append.mp h with left | right
    · exact List.mem_append.mpr (.inl (ht left))
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (hb _ right))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))

theorem trace_mem (rs : List Region) (top : Nat) : program (plan rs top) ⊆ window := by
  unfold plan
  generalize (pending rs 0 top).length = n
  suffices ∀ x, program (planFrom rs top n x) ⊆ window from this 0
  induction n with
  | zero => exact fun _ => List.nil_subset _
  | succ n ih =>
    intro x
    rw [planFrom]
    dsimp only [program]
    rw [List.flatMap_cons,List.append_subset]
    refine ⟨discover_mem ..,?_⟩
    split
    · exact ih _
    exact List.nil_subset _

end Search
end M0.Runtime.Geometry.Normalize
