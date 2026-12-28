import M0.Memory.Regions.Reserved.Base
import M0.Memory.Regions.DramBoot

/-! The continuation for a cut is the precondition of the next cut.
The inspected registers and stack bytes must be re-established for
every incoming register file and stack matching the preceding cut. -/
namespace M0.Regions.Reserved
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def allRows := Reset.dramRows ++ extraRows

theorem covered (route : List Nat) : ∀ x ∈ code (replay table route), x ∈ allRows := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hm := replay_mem table route hi
  simp only [table, Args.table, List.flatten_append, List.mem_append] at hm
  simp only [allRows, Reset.dramRows, Reset.iteratorRows, Search.availableRows, List.mem_append]
  rcases hm with ((h | h) | h) | h
  · left; left; left; left; left; left
    exact List.mem_map.mpr ⟨i, List.mem_append.mpr (Or.inr h), rfl⟩
  · left; left; left; left; left; right; left
    exact List.mem_map.mpr ⟨i, h, rfl⟩
  · left; left; left; right
    exact List.mem_map.mpr ⟨i, h, rfl⟩
  · right
    exact List.mem_map.mpr ⟨i, h, rfl⟩

def route := route0 ++ route1 ++ route2 ++ route3 ++ route4 ++ route5 ++ route6 ++ route7 ++ route8

set_option maxRecDepth 262144 in
theorem counts : (replay table route).length = 108209 ∧ extraRows.length = 34 := by decide +kernel

theorem visited : ∀ x ∈ extraRows, x ∈ code (replay table route) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  let prev := Args.table ++ Search.Extra.all
  have h : ((List.range Sites.all.length).map (prev.length + ·)).isSublist route = true := by
    unfold prev
    decide +kernel
  have hj' := (List.isSublist_iff_sublist.mp h).subset
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  refine List.mem_flatMap.mpr ⟨_, hj', ?_⟩
  change i ∈ ((prev ++ Sites.all)[prev.length + j]?).getD []
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
  exact hm

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Certificate.path {a b : Point} {indices : List Nat} (hc : Certificate a b indices)
    (cpu : CPU) {c : MConf} (hk : Config (GF := GF) c)
    (ro dt : Bytes) (hi : inputOK ro dt = true) :
    Mapped.path (GF := GF) cpu c a.pc (a.own cpu ro dt) allRows b.pc (b.own cpu ro dt) := by
  intro img ho
  unfold Point.own resumeAt
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, H, HΦ⟩
  icases H with ⟨%r, %lo, %gap, %hr, Hs⟩
  have ht := hc r lo gap ro dt
  obtain ⟨h1, h2⟩ := project_eq ro dt hi
  rw [h1, h2, a.seed_eq _ _ _ _ _ hr.1] at ht
  have he := path_subset (observe_boot cpu hk ht hr.2
    (keeps_replay (table := table) (by decide +kernel) indices)
    (b.sound cpu ro dt)) (covered indices) img ho
  unfold resumeAt Point.own at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs HΦ

end M0.Regions.Reserved
