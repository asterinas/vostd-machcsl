import M0.Runtime.Kspace.Table.Cursor.Code

/-! The optimistic root walk in cursor_new. The root path jumps to
the lock immediately. The child path reads the selected pointer and
stops when the requested locking level is reached. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL M0.Early

def entry := rv_pc% KA.cursorNew [86]
def exitPC := rv_pc% KA.cursorNew [70]
def comparePC := rv_pc% KA.cursorNew [88]
def loadPC := rv_pc% KA.cursorNew [99]
def branchPC := rv_pc% KA.cursorNew [143]
def childPC := rv_pc% KA.cursorNew [150]
def rootPC := rv_pc% KA.cursorNew [211]

def test := rv_sites% KA.tableCursorSnapshot [entry,comparePC]
def locate := rv_sites% KA.tableCursorSnapshot [comparePC,loadPC]
def read := rv_sites% KA.tableCursorSnapshot [loadPC,rv_pc% KA.cursorNew [104]]
def check := rv_sites% KA.tableCursorSnapshot [branchPC,rv_pc% KA.cursorNew [148]]
def child := rv_sites% KA.tableCursorSnapshot [childPC,rv_pc% KA.cursorNew [154]]
def rootPath := rv_sites% KA.tableCursorSnapshot [rootPC,rv_pc% KA.cursorNew [213]]
def descend := locate ++ read ++ check ++ child
def sites := test ++ descend ++ rootPath
def rows := code sites

theorem size : rows.length = 29 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Find
