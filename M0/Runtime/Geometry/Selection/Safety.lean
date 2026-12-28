import M0.Runtime.Geometry.Selection.Spec
import M0.Memory.FrameMeta.Extrema.Proof

/-! The selected pools cannot bridge gaps or skip reservations. Each
nonempty range comes from a single usable row, clipped at 4 GiB. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL M0.Bare M0.Mapped M0.Regions.Normalize M0.FrameMeta M0.FrameMeta.Extrema

/-- The same source row must cover a whole nonempty pool. -/
def FromRow (rs : List Region) (a z : Addr) : Prop :=
  a = 0 ∧ z = 0 ∨ ∃ x ∈ rs, x.tag = 8 ∧ x.start.toNat ≤ a.toNat ∧ a.toNat < z.toNat ∧ z.toNat ≤ x.stop

structure Winners.Inside (s : Winners) (rs : List Region) : Prop where
  low : FromRow rs s.a s.z
  high : FromRow rs s.u s.w
  below : s.z.toNat ≤ 2^32
  above : s.w = 0 ∨ 2^32 ≤ s.u.toNat

theorem Winners.Inside.valid {s : Winners} {rs : List Region} (h : s.Inside rs) : s.Valid := by
  have le {a z : Addr} : FromRow rs a z → a.toNat ≤ z.toNat := by
    rintro (⟨rfl,rfl⟩ | ⟨_,_,_,_,lt,_⟩)
    · exact Nat.le_refl _
    exact Nat.le_of_lt lt
  exact ⟨le h.low,le h.high⟩

theorem Winners.Inside.step {s : Winners} {rs : List Region} {x : Region}
    (h : s.Inside rs) (m : x ∈ rs) (ok : SoundRow x) : (s.step x).Inside rs := by
  by_cases t : x.tag = 8
  · rw [Winners.step,ite_eq_left t,Winners.replace]
    have lo : min x.stop (2^32) < 2^64 := by omega
    have hi := ok.2
    have cut : max x.start.toNat (2^32) < 2^64 := by omega
    constructor
    · by_cases k : s.keep x = true
      · simp only [k,ite_true]; exact h.low
      simp only [ite_eq_right k]
      refine .inr ⟨x,m,t,Nat.le_refl _,?_⟩
      have more : s.low < lowBytes x := Nat.lt_of_not_le fun v => k (decide_eq_true v)
      unfold lowBytes at more
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
      omega
    · by_cases k : s.take x = true
      · simp only [k,ite_true]
        refine .inr ⟨x,m,t,?_⟩
        have more : s.high < highBytes x := of_decide_eq_true k
        unfold highBytes at more
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt cut]
        omega
      simp only [ite_eq_right k]; exact h.high
    · split
      · exact h.below
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
      omega
    · dsimp only
      split
      · right
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cut]
        omega
      exact h.above
  rwa [Winners.step,ite_eq_right t]

theorem inside {rs : List Region} (ok : ∀ x ∈ rs, SoundRow x) :
    (vacant.select rs).Inside rs := by
  have go (xs : List Region) (sub : xs ⊆ rs) (s : Winners) (h : s.Inside rs) :
      (s.select xs).Inside rs := by
    induction xs generalizing s with
    | nil => exact h
    | cons x xs ih =>
      have m := sub List.mem_cons_self
      exact ih (fun _ hy => sub (List.mem_cons_of_mem _ hy)) _ (h.step m (ok x m))
  exact go rs (fun _ m => m) vacant ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,by decide,.inl rfl⟩

theorem FromRow.usable {rs : List Region} {a z : Addr} {p : Nat}
    (h : FromRow rs a z) (hit : a.toNat ≤ p ∧ p < z.toNat) : Extrema.usable rs p := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,m,t,lo,_,hi⟩
  · omega
  exact ⟨x,m,t,Nat.le_trans lo hit.1,Nat.lt_of_lt_of_le hit.2 hi⟩

def Winners.contains (s : Winners) (p : Nat) : Prop :=
  (s.a.toNat ≤ p ∧ p < s.z.toNat) ∨ (s.u.toNat ≤ p ∧ p < s.w.toNat)

theorem soundRows {rs : List Region} (t : Table rs) : ∀ x ∈ rs, SoundRow x := by
  intro x m
  obtain ⟨pos,_,_,top⟩ := t.entries x m
  exact ⟨by unfold Region.stop; omega,top⟩

theorem usable {rs : List Region} (t : Table rs) {p : Nat} (hit : (vacant.select rs).contains p) :
    Extrema.usable rs p := by
  have h := inside (soundRows t)
  exact hit.elim h.low.usable h.high.usable

theorem excludesReserved {rs : List Region} (t : Table rs) {p : Nat}
    (hit : (vacant.select rs).contains p) {x : Region} (m : x ∈ rs) (busy : x.tag ≠ 8) :
    ¬ x.contains p :=
  t.reserved (usable t hit) m busy

end M0.Runtime.Geometry.Selection
