import M0.Code.TableDownImage
import M0.Runtime.Kspace.Table.DirectMap.Loop.Code

/-! The loop exit calls Cursor::drop. Its inactive-slot loop revisits
three instructions before the tail call to dfs_release_lock. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL M0.Early

def entry := Loop.finishedPC
def returnPC := rv_pc% KA.initKernelTable [162]
def bodyPC := KA.cursorDrop
def currentPC := rv_pc% KA.cursorDrop [2]
def boundPC := rv_pc% KA.cursorDrop [5]
def initPC := rv_pc% KA.cursorDrop [7]
def clearPC := rv_pc% KA.cursorDrop [11]
def checkPC := rv_pc% KA.cursorDrop [14]
def takePC := rv_pc% KA.cursorDrop [16]
def sizePC := rv_pc% KA.cursorDrop [22]
def rangePC := rv_pc% KA.cursorDrop [29]
def shiftPC := rv_pc% KA.cursorDrop [32]
def restorePC := rv_pc% KA.cursorDrop [33]
def tailPC := rv_pc% KA.cursorDrop [37]
def past := rv_pc% KA.cursorDrop [39]
def absentPC := rv_pc% KA.cursorDrop [46]
def overflowPC := rv_pc% KA.cursorDrop [50]
def invalidPC := rv_pc% KA.cursorDrop [56]
def exitPC := KA.unlockCursor

def call := rv_sites% KA.tableDownSnapshot [entry,returnPC]
def push := rv_sites% KA.tableDownSnapshot [bodyPC,currentPC]
def bounds := rv_sites% KA.tableDownSnapshot [currentPC,initPC]
def setup := rv_sites% KA.tableDownSnapshot [initPC,clearPC]
def clear := rv_sites% KA.tableDownSnapshot [clearPC,checkPC]
def check := rv_sites% KA.tableDownSnapshot [checkPC,takePC]
def take := rv_sites% KA.tableDownSnapshot [takePC,sizePC]
def sizeSites := rv_sites% KA.tableDownSnapshot [sizePC,rangePC]
def load := rv_sites% KA.tableDownSnapshot [rangePC,shiftPC]
def shift := rv_row% KA.tableDownSnapshot [shiftPC]
def restore := rv_sites% KA.tableDownSnapshot [restorePC,past]

def before := push ++ (bounds ++ setup)
def after := (check ++ take) ++ (sizeSites ++ load)
def bodyRows := ((code before ++ code clear) ++ code after) ++
  ([(shiftPC,shift)] ++ code restore)
def rows := code call ++ bodyRows

theorem size : rows.length = 42 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Drop
