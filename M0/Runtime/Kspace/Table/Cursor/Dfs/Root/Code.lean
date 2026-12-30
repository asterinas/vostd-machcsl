import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Code
import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Code

/-! A recursive call executes the same immutable DFS rows as
its caller. Keep just one copy of the function and lock windows. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Root
open MachCSL M0.Early

def entry := Read.entry
def recursive := Start.rows ++ Empty.rows
def visitRows := ((Read.rows ++ Decode.rows) ++ Descend.rows) ++ recursive
def rows := (recursive ++ Decode.rows) ++ Descend.rows

theorem coverage :
    ((visitRows ++ Step.rows) ++ code Empty.restore) ⊆ rows := by
  intro x h
  simp only [rows,visitRows,recursive,Empty.rows,Empty.scanRows,List.mem_append] at h ⊢
  rcases h with (((((load|decode)|descend)|recurse)|step)|restore)
  · exact .inl (.inl (.inr (.inl (.inl load))))
  · exact .inl (.inr decode)
  · exact .inr descend
  · exact .inl (.inl recurse)
  · exact .inl (.inl (.inr (.inl (.inr step))))
  · exact .inl (.inl (.inr (.inr restore)))

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
