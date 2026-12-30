import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Code

/-! The pointer case observes the parent level, builds the descriptor
address and prepares both caller arguments to acquire the child. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
open MachCSL M0.Early

def entry := Read.validPC
def testPC := rv_pc% KA.cursorDfs [83]
def bodyPC := rv_pc% KA.cursorDfs [85]
def exitPC := rv_pc% KA.cursorDfs [91]

def levelRow := rv_row% KA.tableDfsSnapshot [entry]
def test := rv_sites% KA.tableDfsSnapshot [testPC,bodyPC]
def body := rv_sites% KA.tableDfsSnapshot [bodyPC,exitPC]
def rows := [(entry,levelRow)] ++ code test ++ code body

theorem size : rows.length = 9 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
