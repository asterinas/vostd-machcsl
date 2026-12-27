import M0.DeviceTree.Arguments.ArgsSchedule
import M0.Runtime.Early.EarlyPath

/-! The second search shares the code of the first. Its route includes
Chosen::bootargs and parse_initramfs_range from the linked kernel.
The device tree and read-only data outside the samples are arbitrary. -/

namespace M0.Args

open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

def returnPC : Addr := (KA.infoSlow + 0xfe)
def table : Blocks := Early.Sites.all ++ Extra.all
def program : List Site := replay table indices
def extraRows : Switch.Code := code Extra.all.flatten

def projectRO (ro : Bytes) : Bytes := argName.overlay (argTable.overlay ro)
def projectDT (dt : Bytes) : Bytes := argStrings.overlay (argStruct.overlay dt)

def inputOK (ro dt : Bytes) : Bool :=
  argTable.matchesBytes ro && argName.matchesBytes ro &&
  argStruct.matchesBytes dt && argStrings.matchesBytes dt

theorem project_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    projectRO ro = ro ∧ projectDT dt = dt := by
  simp only [inputOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hn⟩, ha⟩, hb⟩ := h
  simp only [projectRO, projectDT, Sample.overlay_eq _ _ ht, Sample.overlay_eq _ _ hn,
    Sample.overlay_eq _ _ ha, Sample.overlay_eq _ _ hb, and_self]

theorem counts : program.length = 25610 ∧ extraRows.length = 259 := by decide +kernel

theorem nodup : ((chosenRows ++ extraRows).map Prod.fst).Nodup :=
  (fresh_sound 0 _ (by decide +kernel)).1

theorem covered : ∀ x ∈ code program, x ∈ chosenRows ++ extraRows := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hm := replay_mem table indices hi
  rw [table, List.flatten_append, List.mem_append] at hm
  apply List.mem_append.mpr
  rcases hm with h | h
  · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_append.mpr (Or.inr h), rfl⟩)
  exact Or.inr (List.mem_map.mpr ⟨i, h, rfl⟩)

theorem extra_visited : ∀ x ∈ extraRows, x ∈ code program := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have h : ((List.range Extra.all.length).map (Early.Sites.all.length + ·)).isSublist indices =
      true := by decide +kernel
  have hj' := (List.isSublist_iff_sublist.mp h).subset
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  refine List.mem_flatMap.mpr ⟨_, hj', ?_⟩
  rw [table, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj]
  exact hm

end M0.Args
