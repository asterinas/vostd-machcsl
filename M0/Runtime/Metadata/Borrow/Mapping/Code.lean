import M0.Runtime.Metadata.Borrow.Grow.Code
import M0.Runtime.Metadata.Borrow.Leaf.Code
import M0.Runtime.Metadata.Borrow.Follow.Code

/-! Code for the descriptor page-table walk. Include shared library
paths once, reusing the encoder and the earlier AP memset windows. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL M0.Early Allocation

def extra := Grow.extra ++ (Leaf.extra ++ Follow.rows)
def rows := extra ++ ((Encode.rows ++ Memset.rows) ++ (Index.rows ++ Lookup.rows))

theorem followRows (l : Reserve.Level) : Follow.rowsAt l ⊆ rows := by
  intro x h
  cases l <;> simp only [rows,extra,Follow.rows,List.mem_append,h,true_or,or_true]

theorem nextRows : Index.rows ++ Lookup.rows ⊆ rows :=
  fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem growRows (l : Reserve.Level) : Grow.rows l ⊆ rows := by
  intro x h
  rcases List.mem_append.mp (Grow.covered l h) with e | e
  · exact List.mem_append_left _ (List.mem_append_left _ e)
  exact List.mem_append_right _ (List.mem_append_left _ e)

theorem leafRows : Leaf.rows ⊆ rows := by
  intro x h
  have select : x ∈ Early.code PageEntry.select → x ∈ Encode.rows := by
    unfold PageEntry.select Encode.rows Early.code
    intro h; exact List.map_subset _ (List.take_subset _ _) h
  have includeLeaf : x ∈ Leaf.extra → x ∈ rows :=
    fun mem => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem))
  have includeShared : x ∈ Encode.rows → x ∈ rows :=
    fun mem => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ mem))
  simp only [Leaf.rows,Leaf.extra,PageEntry.rows,List.mem_append] at h includeLeaf
  grind only

end M0.Runtime.Metadata.Borrow.Mapping
