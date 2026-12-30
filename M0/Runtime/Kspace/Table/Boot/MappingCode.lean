import M0.Runtime.Kspace.Table.Boot.FirstMapping
import M0.Runtime.Metadata.Borrow.Mapping.Code

/-! Share the existing descriptor PTE encoder. Reassembly works with
persistent instruction windows in any order, including repeated sites. -/
namespace M0.Runtime
open MachCSL M0.Mapped Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem Replay.Program.windowsOfParts (img : Image) {xs ys zs : Switch.Code}
    (hs : ∀ x ∈ xs, x ∈ ys ∨ x ∈ zs) :
    windows img ys ∗ windows img zs ⊢@{IProp GF} windows img xs := by
  induction xs with
  | nil =>
    rw [windows,Binary.windows]
    iintro _
    iempintro
  | cons x xs ih =>
    rw [windows,Binary.windows]
    iintro ⟨#Hy,#Hz⟩
    isplit
    · rcases hs x (.head _) with left | right
      · iapply memberWindow (x := x) img left $$ Hy
      iapply memberWindow (x := x) img right $$ Hz
    iapply ih (fun y hy => hs _ (.tail _ hy))
    iframe Hy Hz

namespace Kspace.Table.Boot
open Metadata.Borrow
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

def extraRows := leafRows ++ storeRows ++ DirectMap.PTE.Return.rows ++
  DirectMap.Replace.Return.rows ++ DirectMap.Tail.rows ++ DirectMap.Forward.rows

omit [Board] in
theorem splitSize : extraRows.length = 187 ∧ PageEntry.rows.length = 59 := by decide +kernel

theorem mappingWindows (img : Image) :
    windows img Mapping.rows ∗ windows img extraRows ⊢@{IProp GF} windows img mappingRows := by
  apply Replay.Program.windowsOfParts
  intro x hit
  have enc : x ∈ PageEntry.rows → x ∈ Mapping.rows := by
    intro hx
    apply Mapping.leafRows
    simp only [Leaf.rows,List.mem_append]
    exact Or.inl (Or.inl (Or.inr hx))
  simp only [mappingRows,forwardRows,replacedRows,publishRows,installRows,extraRows,
    List.mem_append] at hit ⊢
  grind only

end Kspace.Table.Boot
end M0.Runtime
