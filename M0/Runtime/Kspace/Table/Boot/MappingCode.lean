import M0.Runtime.Kspace.Table.Boot.FirstMapping
import M0.Runtime.Metadata.Borrow.Mapping.Code

/-! Share the descriptor encoder and identify the remaining call sites
without requiring another copy of their instruction windows. -/
namespace M0.Runtime.Kspace.Table.Boot
open Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

theorem splitSize : extraRows.length = 187 ∧ PageEntry.rows.length = 59 := by decide +kernel

theorem mappingSites : mappingRows ⊆ Mapping.rows ++ extraRows := by
  intro x hit
  have enc : x ∈ PageEntry.rows → x ∈ Mapping.rows := by
    intro hx
    apply Mapping.leafRows
    simp only [Leaf.rows,List.mem_append]
    exact Or.inl (Or.inl (Or.inr hx))
  simp only [mappingRows,forwardRows,replacedRows,publishRows,installRows,extraRows,
    List.mem_append] at hit ⊢
  grind only

end M0.Runtime.Kspace.Table.Boot
