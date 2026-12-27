import M0.Memory.Regions.Schedule
import M0.DeviceTree.Arguments.ArgsRoute

/-! Candidate inputs for the memory node and the region iterator.
Use the same shared block table as the previous device-tree calls. -/

namespace M0.Regions.Search

open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

def iteratorPC : Addr := KA.parse_memory_regions + 0xb8
def table : Blocks := Args.table ++ Extra.all
def program : List Site := replay table indices
def extraRows : Switch.Code := code Extra.all.flatten

def projectRO (ro : Bytes) : Bytes := roName.overlay (roTable.overlay ro)
def projectDT (dt : Bytes) : Bytes := dtStrings.overlay (dtStruct.overlay dt)

def inputOK (ro dt : Bytes) : Bool :=
  roTable.matchesBytes ro && roName.matchesBytes ro &&
  dtStruct.matchesBytes dt && dtStrings.matchesBytes dt

theorem project_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    projectRO ro = ro ∧ projectDT dt = dt := by
  simp only [inputOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hn⟩, ha⟩, hb⟩ := h
  simp only [projectRO, projectDT, Sample.overlay_eq _ _ ht, Sample.overlay_eq _ _ hn,
    Sample.overlay_eq _ _ ha, Sample.overlay_eq _ _ hb, and_self]

theorem counts : program.length = 11866 ∧ extraRows.length = 338 := by decide +kernel

/-- Every executed instruction is backed by a previously verified window
or a window from this call. The older code includes the outer caller. -/
theorem covered {rest more : Switch.Code} : ∀ x ∈ code program,
    x ∈ ((chosenRows ++ (Args.extraRows ++ rest)) ++ more) ++ extraRows := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hm := replay_mem table indices hi
  rw [table, Args.table, List.flatten_append, List.flatten_append, List.mem_append,
    List.mem_append] at hm
  simp only [List.mem_append]
  rcases hm with (h | h) | h
  · exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨i, List.mem_append.mpr (Or.inr h), rfl⟩)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (List.mem_map.mpr ⟨i, h, rfl⟩))))
  exact Or.inr (List.mem_map.mpr ⟨i, h, rfl⟩)

theorem extra_visited : ∀ x ∈ extraRows, x ∈ code program := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have h : ((List.range Extra.all.length).map (Args.table.length + ·)).isSublist indices =
      true := by decide +kernel
  have hj' := (List.isSublist_iff_sublist.mp h).subset
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  refine List.mem_flatMap.mpr ⟨_, hj', ?_⟩
  rw [table, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj]
  exact hm

end M0.Regions.Search
