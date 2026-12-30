import M0.Code.TableDfsImage
import M0.Code.TableCursorImage
import M0.Code.Instruction
import M0.Runtime.Early.EarlyCoverage

/-! Enter dfs_acquire_lock and compute the first PTE to visit. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

def entry := KA.cursorDfs
def savePC := rv_pc% KA.cursorDfs [14]
def levelPC := rv_pc% KA.cursorDfs [16]
def testPC := rv_pc% KA.cursorDfs [17]
def boundsPC := rv_pc% KA.cursorDfs [19]
def spanPC := rv_pc% KA.cursorDfs [26]
def shiftPC := rv_pc% KA.cursorDfs [29]
def offsetPC := rv_pc% KA.cursorDfs [30]
def roundPC := rv_pc% KA.cursorDfs [34]
def comparePC := rv_pc% KA.cursorDfs [39]
def indexPC := rv_pc% KA.cursorDfs [40]
def basePC := rv_pc% KA.cursorDfs [45]
def limitPC := rv_pc% KA.cursorDfs [52]
def maskPC := rv_pc% KA.cursorDfs [58]
def spillPC := rv_pc% KA.cursorDfs [61]
def exitPC := rv_pc% KA.cursorDfs [76]
def returnPC := rv_pc% KA.cursorDfs [101]
def panicPC := rv_pc% KA.cursorDfs [123]

def prologue := rv_sites% KA.tableDfsSnapshot [entry,savePC]
def save := rv_sites% KA.tableDfsSnapshot [savePC,levelPC]
def levelRow := rv_row% KA.tableDfsSnapshot [levelPC]
def test := rv_sites% KA.tableDfsSnapshot [testPC,boundsPC]
def bounds := rv_sites% KA.tableDfsSnapshot [boundsPC,spanPC]
def span := rv_sites% KA.tableDfsSnapshot [spanPC,shiftPC]
def shift := rv_row% KA.tableDfsSnapshot [shiftPC]
def offset := rv_sites% KA.tableDfsSnapshot [offsetPC,roundPC]
def roundUp := rv_sites% KA.tableDfsSnapshot [roundPC,comparePC]
def compareSite := rv_sites% KA.tableDfsSnapshot [comparePC,indexPC]
def index := rv_sites% KA.tableDfsSnapshot [indexPC,basePC]
def base := rv_sites% KA.tableDfsSnapshot [basePC,limitPC]
def limits := rv_sites% KA.tableDfsSnapshot [limitPC,maskPC]
def mask := rv_sites% KA.tableDfsSnapshot [maskPC,spillPC]
def spill := rv_sites% KA.tableDfsSnapshot [spillPC,rv_pc% KA.cursorDfs [64]]

def before := prologue ++ save
def inspect := test ++ bounds ++ span
def rangeSites := offset ++ roundUp ++ compareSite
def enterSites := ((index ++ base) ++ limits) ++ (mask ++ spill)
def prefixRows := (code before ++ [(levelPC,levelRow)]) ++ (code inspect ++ [(shiftPC,shift)])
def rows := prefixRows ++ (code rangeSites ++ code enterSites)

theorem size : rows.length = 64 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
