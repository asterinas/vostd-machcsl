import M0.Runtime.Kspace.Table.DirectMap.Release.Code
import M0.Code.TableRecursiveImage

/-! A valid pointer enters the recursive part of dfs_release_lock.
Both comparisons clamp the arguments to the current entry's range. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL M0.Early

def levelPC := rv_pc% KA.unlockCursor [74]
def testPC := rv_pc% KA.unlockCursor [75]
def lowPC := rv_pc% KA.unlockCursor [77]
def highPC := rv_pc% KA.unlockCursor [80]
def callPC := rv_pc% KA.unlockCursor [57]
def jumpPC := rv_pc% KA.unlockCursor [61]

def read := rv_sites% snapshot [startPC,levelPC]
def levelRow := rv_row% KA.tableRecursiveSnapshot [levelPC]
def test := rv_sites% KA.tableRecursiveSnapshot [testPC,lowPC]
def low := rv_sites% KA.tableRecursiveSnapshot [lowPC,rv_pc% KA.unlockCursor [79]]
def setLow := rv_sites% KA.tableRecursiveSnapshot [rv_pc% KA.unlockCursor [79],highPC]
def high := rv_sites% KA.tableRecursiveSnapshot [highPC,rv_pc% KA.unlockCursor [82]]
def setHigh := rv_sites% KA.tableRecursiveSnapshot [rv_pc% KA.unlockCursor [82],finishPC]
def call := rv_sites% KA.tableRecursiveSnapshot [callPC,stepPC]

def span := (low ++ setLow) ++ (high ++ setHigh)
def extra := ([(levelPC,levelRow)] ++ code test) ++ code span ++ code call
def rows := code read ++ extra

theorem size : extra.length = 16 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
