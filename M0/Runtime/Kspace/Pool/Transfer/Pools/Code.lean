import M0.Runtime.Kspace.Pool.Transfer.Global.Code
import M0.Runtime.Kspace.Pool.LocalInsert.Code

/-! The global split already owns the normal get_slot route.
Only its error sites are added for the local buddy lookup. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early FrameAllocator

def rows := Transfer.rows ++ Global.rows ++ LocalInsert.localRows ++ code Resolve.error

theorem transferRows : Transfer.rows ⊆ rows :=
  fun _ hit => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hit))

theorem globalRows : Global.rows ⊆ rows :=
  fun _ hit => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit))

private theorem lookupRows : code (Resolve.sites false false) ⊆ Global.rows := by
  intro r hit
  simp only [Global.rows,Global.bodyRows,Global.finishRows,Split.rows,Split.roundRows,
    Split.lookupRows,List.mem_append]
  grind only

theorem localRows : LocalInsert.rows ⊆ rows := by
  intro r hit
  rcases List.mem_append.mp hit with inside | lookup
  · exact List.mem_append_left _ (List.mem_append_right _ inside)
  have sub : r ∈ code (Resolve.sites false false) ∨ r ∈ code Resolve.error := by
    simp only [Resolve.sites,Resolve.rows,Bool.false_eq_true,ite_false,Early.code,
      List.map_append,List.mem_append] at lookup ⊢
    grind only
  exact sub.elim (fun h => globalRows (lookupRows h)) (List.mem_append_right _)

end M0.Runtime.Kspace.Pool.Transfer.Pools
