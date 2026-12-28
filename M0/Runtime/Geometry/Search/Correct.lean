import M0.Runtime.Geometry.Search.Sweep

/-! Pointwise semantics of the emitted intervals. An uncovered byte has
the default tag 1. An overlap uses the least unsigned discriminant among
all source records containing the byte. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

structure Lowest (rs : List Region) (x : Nat) (tag : BitVec 8) : Prop where
  least : ∀ b ∈ rs, b.contains x → tag.toNat ≤ b.tag.toNat
  source : (∃ b ∈ rs, b.contains x ∧ b.tag = tag) ∨
    (tag = 1 ∧ ∀ b ∈ rs, ¬ b.contains x)

private theorem cover {a : Region} {x : Nat} (fit : a.stop < 2^64) (hx : x < 2^64) :
    covers (word x) a = true ↔ a.contains x := by
  have eq : (word x).toNat = x := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  rw [covers,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    BitVec.ult_iff_toNat_lt,BitVec.ult_iff_toNat_lt,eq,stop_nat fit,Region.contains]
  omega

private theorem wide_nat (v : BitVec 8) : (wide v).toNat = v.toNat := by
  simp [wide]
  omega

private theorem choose {x : Nat} {a : Region} (fit : a.stop < 2^64) (hx : x < 2^64)
    (acc : BitVec 8) :
    let t := (tagFold (word x)).update acc a
    t.toNat ≤ acc.toNat ∧ (a.contains x → t.toNat ≤ a.tag.toNat) ∧
      (t = acc ∨ a.contains x ∧ a.tag = t) := by
  dsimp only [tagFold,keepTag,score]
  by_cases h : a.contains x
  · simp only [ite_eq_left ((cover fit hx).mpr h),BitVec.ult_iff_toNat_lt,wide_nat,h,true_implies,true_and]
    split <;> simp <;> omega
  · simp only [ite_eq_right (mt (cover fit hx).mp h),BitVec.ult_iff_toNat_lt,wide_nat,
      h,false_implies,false_and,or_false,true_and]
    split
    · simp
    · rename_i ge
      have he : (255 : BitVec 8) = acc := by
        apply BitVec.eq_of_toNat_eq
        change ¬ acc.toNat < 255 at ge
        change 255 = acc.toNat
        have := acc.isLt
        omega
      rw [he]
      simp

private theorem minimum {rs : List Region} {x : Nat} (fits : ∀ a ∈ rs, a.stop < 2^64)
    (hx : x < 2^64) (acc : BitVec 8) :
    let t := rs.foldl (tagFold (word x)).update acc
    t.toNat ≤ acc.toNat ∧ (∀ a ∈ rs, a.contains x → t.toNat ≤ a.tag.toNat) ∧
      (t = acc ∨ ∃ a ∈ rs, a.contains x ∧ a.tag = t) := by
  induction rs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.forall_mem_cons.mp fits
    obtain ⟨le,least,src⟩ := choose ha hx acc
    obtain ⟨le',least',src'⟩ := ih hr ((tagFold (word x)).update acc a)
    dsimp only [List.foldl_cons]
    refine ⟨Nat.le_trans le' le,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | m
      · exact fun h => Nat.le_trans le' (least h)
      exact least' b m
    · rcases src' with eq | ⟨b,hb,atB,tag⟩
      · rw [eq]
        rcases src with h | ⟨atA,tag⟩
        · exact .inl h
        exact .inr ⟨a,List.mem_cons_self,atA,tag⟩
      exact .inr ⟨b,List.mem_cons_of_mem _ hb,atB,tag⟩

theorem tag_correct {rs : List Region} {x : Nat} (fits : ∀ a ∈ rs, a.stop < 2^64)
    (hx : x < 2^64) : Lowest rs x (tagResult (word x) rs) := by
  induction rs with
  | nil => exact ⟨by simp,.inr ⟨rfl,by simp⟩⟩
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.forall_mem_cons.mp fits
    rw [tagResult]
    split
    · rename_i h
      obtain ⟨le,least,src⟩ := minimum hr hx a.tag
      refine ⟨?_,.inl ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | m
        · exact fun _ => le
        exact least b m
      · rcases src with eq | ⟨b,hb,atB,t⟩
        · exact ⟨a,List.mem_cons_self,(cover ha hx).mp h,eq.symm⟩
        exact ⟨b,List.mem_cons_of_mem _ hb,atB,t⟩
    · rename_i h
      have miss := mt (cover ha hx).mpr h
      obtain ⟨least,src⟩ := ih hr
      refine ⟨?_,?_⟩
      · intro b hb ht
        rcases List.mem_cons.mp hb with rfl | m
        · contradiction
        exact least b m ht
      · rcases src with ⟨b,hb,atB,t⟩ | ⟨eq,none⟩
        · exact .inl ⟨b,List.mem_cons_of_mem _ hb,atB,t⟩
        exact .inr ⟨eq,List.forall_mem_cons.mpr ⟨miss,none⟩⟩

private theorem endpoints {a : Region} {rs : List Region} (h : a ∈ rs) :
    a.start.toNat ∈ cuts rs ∧ a.stop ∈ cuts rs := by
  induction rs with
  | nil => contradiction
  | cons b rest ih =>
    rw [cuts]
    rcases List.mem_cons.mp h with rfl | m
    · simp
    obtain ⟨lo,hi⟩ := ih m
    simp [lo,hi]

private theorem stable {rs : List Region} {x z y : Nat} (cut : NextCut x (cuts rs) z)
    (lo : x ≤ y) (hi : y < z) {a : Region} (ha : a ∈ rs) :
    a.contains x ↔ a.contains y := by
  obtain ⟨start,stop⟩ := endpoints ha
  have first := cut.least _ start
  have last := cut.least _ stop
  unfold Region.contains
  omega

private theorem stored (t : BitVec 8) : Store.value .sb (wide t) = t := by
  change BitVec.extractLsb' 0 8 (BitVec.setWidth 64 t) = t
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,hi,Nat.zero_add,decide_true,
    Bool.true_and,show i < 64 by omega]

private theorem point {rs : List Region} {top x : Nat} (fits : ∀ a ∈ rs, a.stop < 2^64)
    (endpt : top ∈ cuts rs) (positive : x < top)
    (y : Nat) (hy : (discover rs x).row.contains y) :
    Lowest rs y (discover rs x).row.tag := by
  have cut := discover_next fits endpt positive
  have bound := cut.least top endpt positive
  have ht := cut_fits fits endpt
  obtain ⟨start,_,stop⟩ := span_eq cut.progress (by omega) (Store.value .sb (discover rs x).tag)
  rw [Region.contains,Interval.row] at hy
  change (span x _ _).start.toNat ≤ y ∧ y < (span x _ _).stop at hy
  rw [start,stop] at hy
  have same := fun {a} (h : a ∈ rs) => stable cut hy.1 hy.2 h
  change Lowest rs y (Store.value .sb (wide (tagResult (word x) rs)))
  rw [stored]
  obtain ⟨least,src⟩ := tag_correct fits (show x < 2^64 by omega)
  refine ⟨fun a ha h => least a ha ((same ha).mpr h),?_⟩
  rcases src with ⟨a,ha,h,t⟩ | ⟨eq,absent⟩
  · exact .inl ⟨a,ha,(same ha).mp h,t⟩
  · exact .inr ⟨eq,fun b hb h => absent b hb ((same hb).mpr h)⟩

theorem classified {rs : List Region} {top : Nat} (fits : ∀ a ∈ rs, a.stop < 2^64)
    (positive : 0 < top) (endpt : top ∈ cuts rs) (a : Region)
    (ha : a ∈ (plan rs top).map Interval.row) (x : Nat) (hx : a.contains x) :
    Lowest rs x a.tag := by
  suffices ∀ (n i : Nat), i < top → a ∈ (planFrom rs top n i).map Interval.row →
      Lowest rs x a.tag from this _ _ positive ha
  intro n
  induction n with
  | zero => simp [planFrom]
  | succ n ih =>
    intro i hi m
    rw [planFrom] at m
    dsimp only at m
    rw [List.map_cons,List.mem_cons] at m
    rcases m with rfl | m
    · exact point fits endpt hi x hx
    split at m
    · exact ih _ (by assumption) m
    · contradiction

theorem partition {rs : List Region} {top : Nat} (fits : ∀ a ∈ rs, a.stop < 2^64)
    (positive : 0 < top) (endpt : top ∈ cuts rs) (aligned : ∀ y ∈ cuts rs, y % 4096 = 0) :
    Partition 0 top ((plan rs top).map Interval.row) := by
  have hi := cut_fits fits endpt
  suffices ∀ n i, i < top → i % 4096 = 0 → (pending rs i top).length ≤ n →
      Partition i top ((planFrom rs top n i).map Interval.row) from this _ 0 positive rfl (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i lt _ room
    have h : top ∈ pending rs i top :=
      List.mem_filter.mpr ⟨List.mem_eraseDups.mpr endpt,decide_eq_true ⟨lt,Nat.le_refl _⟩⟩
    have := List.length_pos_of_mem h
    omega
  | succ n ih =>
    intro i lt ai room
    have cut := discover_next fits endpt lt
    have bound := cut.least top endpt lt
    have az := aligned _ cut.member
    rw [planFrom]
    dsimp only
    rw [List.map_cons]
    refine Partition.prepend cut.progress (by omega) ai az ?_
    split
    · have := shorter cut bound
      exact ih _ (by assumption) az (by omega)
    · rw [List.map_nil,Partition]; omega

end Search
end M0.Runtime.Geometry.Normalize
