import M0.Runtime.Format.Info

/-! Reuse the eight windows of memset reserved for AP setup and the
PTE constructor from DFS. Only the inlined callers and leaf-specific
instructions require additional windows in the linked image. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped Metadata.Borrow Blocks

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

private theorem fillRows : Allocation.Memset.rows ⊆ toWriter.rows := by
  have part (p : Replay.Piece) (found : toWriter.lookup p.pc = some p) :
      p.rows ⊆ toWriter.rows := fun _ h => (Replay.Program.selected found).2 _ h
  unfold Allocation.Memset.rows
  simp only [List.append_subset]
  repeat' constructor
  all_goals apply part; kernel_rfl

def throughBorrow := borrowCode ++ (Mapping.rows ++ Leave.rows)

theorem postRows :
    Early.code Unlock.sites ++ (throughBorrow ++ inventoryCode) ⊆ program.rows := by
  rw [program,Replay.Program.rows_reserve]
  intro s h
  simp only [throughBorrow,List.mem_append,Mapping.rows] at h
  have encoder : s ∈ Encode.rows → s ∈ borrowCode := by
    intro e
    simp only [borrowCode,Writeback.allRows,Traversal.throughConversion,
      List.mem_append,e,true_or,or_true]
  have loop : s ∈ Index.rows ∨ s ∈ Lookup.rows → s ∈ borrowCode := by
    intro e
    simp only [borrowCode,afterWalk,Resume.rows,List.mem_append,e,or_true]
  have zero : s ∈ Allocation.Memset.rows → s ∈ toWriter.rows := fun m => fillRows m
  simp only [reservedCode,List.mem_append]
  grind only

theorem Linked.throughOK [Board] {img : Image} (h : Linked img) :
    codeOK img (throughBorrow ++ inventoryCode) = true :=
  Early.codeOK_subset img h.programCode.instructions
    (fun _ m => postRows (List.mem_append_right _ m))

end M0.Runtime.Format.Console
