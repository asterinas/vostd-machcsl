import M0.Code.TableDfsImage
import M0.Runtime.Kspace.Table.Cursor.Code

/-! Test the remaining slot count and load one entry. An invalid
entry branches back before the leaf flags are examined. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Read
open MachCSL M0.Early

def skipPC := rv_pc% KA.cursorDfs [70]
def entry := rv_pc% KA.cursorDfs [76]
def flagsPC := rv_pc% KA.cursorDfs [80]
def validPC := rv_pc% KA.cursorDfs [82]
def boundsPC := rv_pc% KA.cursorDfs [116]

def load := rv_sites% KA.tableDfsSnapshot [entry,flagsPC]
def flags := rv_sites% KA.tableDfsSnapshot [flagsPC,validPC]
def rows := code load ++ code flags

theorem size : rows.length = 6 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Dfs.Read
