import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Code
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Code

/-! Consume one PTE and advance both address bounds. The last step
branches to the restore sequence instead of loading the next slot. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Step
open MachCSL M0.Early

def entry := Read.skipPC
def sites := rv_sites% KA.tableDfsSnapshot [entry,Read.entry]
def rows := code sites

theorem size : rows.length = 6 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Dfs.Step
