import M0.Runtime.Kspace.Table.Cursor.Dfs.Decode.Code
import M0.Runtime.Kspace.Table.Lock.Code

/-! The child lock returns to two independent bound comparisons.
Each comparison may skip a move before the recursive invocation. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
open MachCSL M0.Early

def entry := Decode.exitPC
def resumePC := rv_pc% KA.cursorDfs [93]
def lowerPC := rv_pc% KA.cursorDfs [96]
def highPC := rv_pc% KA.cursorDfs [97]
def upperPC := rv_pc% KA.cursorDfs [99]
def recursePC := rv_pc% KA.cursorDfs [64]
def jumpPC := rv_pc% KA.cursorDfs [68]
def returnPC := Read.skipPC
def exitPC := KA.cursorDfs

def call := rv_sites% KA.tableDfsSnapshot [entry,resumePC]
def low := rv_sites% KA.tableDfsSnapshot [resumePC,lowerPC]
def setLow := rv_sites% KA.tableDfsSnapshot [lowerPC,highPC]
def high := rv_sites% KA.tableDfsSnapshot [highPC,upperPC]
def setHigh := rv_sites% KA.tableDfsSnapshot [upperPC,rv_pc% KA.cursorDfs [101]]
def enter := rv_sites% KA.tableDfsSnapshot [recursePC,returnPC]
def sites := ((low ++ setLow) ++ (high ++ setHigh)) ++ enter

def extra := code call ++ code sites
def rows := (code call ++ Table.Lock.rows) ++ code sites

theorem size : extra.length = 16 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
