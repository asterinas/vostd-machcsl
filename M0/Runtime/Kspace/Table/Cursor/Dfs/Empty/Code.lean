import M0.Runtime.Kspace.Table.Cursor.Dfs.Step.Code

/-! The same rows apply to a whole page and to any nonempty subrange. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
open MachCSL M0.Early

def entry := Read.entry
def restore := rv_sites% KA.tableDfsSnapshot [Start.returnPC,Read.boundsPC]
def scanRows := Read.rows ++ Step.rows
def rows := scanRows ++ code restore

theorem size : rows.length = 27 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
