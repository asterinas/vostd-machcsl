import M0.Code.TableAdvanceImage
import M0.Code.TableMapTailImage
import M0.Code.Project
import M0.Runtime.Early.EarlyDecode

/-! Equal levels skip the index check. A smaller leaf stays in its
table when the index of the next position is nonzero. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward
open MachCSL M0.Early

def entry := KA.moveForward
def savePC := rv_pc% KA.moveForward [1]
def sizePC := rv_pc% KA.moveForward [2]
def loadPC := rv_pc% KA.moveForward [9]
def shiftPC := rv_pc% KA.moveForward [12]
def alignPC := rv_pc% KA.moveForward [13]
def loopPC := rv_pc% KA.moveForward [17]
def popPC := rv_pc% KA.moveForward [28]
def writePC := rv_pc% KA.moveForward [39]
def past := rv_pc% KA.moveForward [43]
def panicPC := rv_pc% KA.moveForward [50]

def push := rv_sites% KA.tableAdvanceSnapshot [entry,sizePC]
def sizeSites := rv_sites% KA.tableAdvanceSnapshot [sizePC,loadPC]
def load := rv_sites% KA.tableAdvanceSnapshot [loadPC,shiftPC]
def shift := rv_row% KA.tableAdvanceSnapshot [shiftPC]
def align := rv_sites% KA.tableAdvanceSnapshot [alignPC,loopPC]
def probe := rv_sites% KA.tableAdvanceSnapshot [loopPC,popPC]
def write := rv_sites% KA.tableAdvanceSnapshot [writePC,past]

namespace Boundary

def levelPC := rv_pc% KA.moveForward [33]
def clear := rv_sites% KA.tableAdvanceSnapshot [popPC,levelPC]
def raise := rv_sites% KA.tableAdvanceSnapshot [levelPC,writePC]
def extra := code (clear ++ raise)

end Boundary

def before := (push ++ sizeSites) ++ load
def rows := (code before ++ [(shiftPC,shift)]) ++ code (align ++ write)
def insideRows := (code before ++ [(shiftPC,shift)]) ++ code ((align ++ probe) ++ write)

theorem size : rows.length = 21 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Forward
