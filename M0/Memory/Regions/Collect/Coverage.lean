import M0.Memory.Regions.Collect.Input
import M0.Memory.Regions.Reserved.Path

namespace M0.Regions.Collect
open MachCSL LeanRV64D M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def allRows := Reserved.allRows ++ extraRows

theorem counts : program.length = 24911 ∧ extraRows.length = 51 := by decide +kernel

theorem covered : ∀ x ∈ code program, x ∈ allRows := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hm := replay_mem table indices hi
  rw [table, List.flatten_append, List.mem_append] at hm
  apply List.mem_append.mpr
  rcases hm with h | h
  · obtain ⟨xs, hs, hi⟩ := List.mem_flatten.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    apply Or.inl
    apply Reserved.covered [j]
    refine List.mem_map.mpr ⟨i, ?_, rfl⟩
    rw [replay, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_eq_getElem hj]
    exact hi
  exact Or.inr (List.mem_map.mpr ⟨i, h, rfl⟩)

theorem visited : ∀ x ∈ extraRows, x ∈ code program := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have h : ((List.range Sites.all.length).map (Reserved.table.length + ·)).isSublist indices =
      true := by decide +kernel
  have hj' := (List.isSublist_iff_sublist.mp h).subset
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  refine List.mem_flatMap.mpr ⟨_, hj', ?_⟩
  rw [table, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
  exact hm

end M0.Regions.Collect
