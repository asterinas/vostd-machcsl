import M0.Runtime.Kspace.Table.Cursor.Code
import M0.Runtime.Kspace.Table.Lock.Code

/-! Lock the selected direct-map subtree and dispatch the recursive
range lock. Two descriptor loads use the existing metadata mapping. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL M0.Early

def entry := rv_pc% KA.cursorNew [70]
def lockPC := rv_pc% KA.cursorNew [76]
def resumePC := rv_pc% KA.cursorNew [78]
def deletedPC := rv_pc% KA.cursorNew [79]
def branchPC := rv_pc% KA.cursorNew [80]
def savePC := rv_pc% KA.cursorNew [216]
def levelPC := rv_pc% KA.cursorNew [217]
def testPC := rv_pc% KA.cursorNew [218]
def fillPC := rv_pc% KA.cursorNew [225]
def shiftPC := rv_pc% KA.cursorNew [226]
def setupPC := rv_pc% KA.cursorNew [227]
def dfsPC := rv_pc% KA.cursorNew [234]
def returnPC := rv_pc% KA.cursorNew [236]
def exitPC := KA.cursorDfs

def enter := rv_sites% KA.tableCursorSnapshot [entry,resumePC]
def adjust := rv_sites% KA.tableCursorSnapshot [resumePC,deletedPC]
def deleted := rv_row% KA.tableCursorSnapshot [deletedPC]
def deletedRows := [(deletedPC,deleted)]
def branch := rv_sites% KA.tableCursorSnapshot [branchPC,rv_pc% KA.cursorNew [81]]
def save := rv_sites% KA.tableCursorSnapshot [savePC,levelPC]
def levelRow := rv_row% KA.tableCursorSnapshot [levelPC]
def levelRows := [(levelPC,levelRow)]
def test := rv_sites% KA.tableCursorSnapshot [testPC,shiftPC]
def shift := rv_row% KA.tableCursorSnapshot [shiftPC]
def shiftRows := [(shiftPC,shift)]
def setup := rv_sites% KA.tableCursorSnapshot [setupPC,returnPC]

def fieldRows := code adjust ++ deletedRows ++ code (branch ++ save) ++ levelRows
def argsRows := code test ++ shiftRows ++ code setup
def suffixRows := fieldRows ++ argsRows
def extra := code enter ++ suffixRows
def rows := (code enter ++ Table.Lock.rows) ++ suffixRows

theorem size : extra.length = 31 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Lock
