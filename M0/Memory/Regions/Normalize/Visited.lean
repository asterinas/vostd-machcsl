import M0.Runtime.Early.EarlySchedule

/-! Coverage can be checked independently of the reset path. -/
namespace M0.Regions.Normalize
open M0.Early

theorem visited (table : Blocks) (indices : List Nat)
    (h : (List.range table.length).isSublist indices = true) :
    ∀ x ∈ code table.flatten, x ∈ code (replay table indices) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  refine List.mem_flatMap.mpr ⟨j, (List.isSublist_iff_sublist.mp h).subset (List.mem_range.mpr hj), ?_⟩
  rw [List.getElem?_eq_getElem hj]
  exact hm

end M0.Regions.Normalize
