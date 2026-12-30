import M0.Runtime.Kspace.Table.Cursor.Code

/-! Construct a cursor for the first direct-map range. The stack
token and source location are spilled before the range check. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL M0.Early

def entry := KA.cursorNew
def spillPC := rv_pc% KA.cursorNew [14]
def orderPC := rv_pc% KA.cursorNew [16]
def intervalPC := rv_pc% KA.cursorNew [20]
def alignPC := rv_pc% KA.cursorNew [29]
def handlePC := rv_pc% KA.cursorNew [42]
def rootPC := rv_pc% KA.cursorNew [45]
def savePC := rv_pc% KA.cursorNew [53]
def biasPC := rv_pc% KA.cursorNew [58]
def setupPC := rv_pc% KA.cursorNew [61]
def exitPC := rv_pc% KA.cursorNew [86]

def prologue := rv_sites% KA.tableCursorSnapshot [entry,spillPC]
def spill := rv_sites% KA.tableCursorSnapshot [spillPC,orderPC]
def order := rv_sites% KA.tableCursorSnapshot [orderPC,intervalPC]
def interval := rv_sites% KA.tableCursorSnapshot [intervalPC,alignPC]
def align := rv_sites% KA.tableCursorSnapshot [alignPC,rv_pc% KA.cursorNew [32]]
def handle := rv_sites% KA.tableCursorSnapshot [handlePC,rootPC]
def rootOps := rv_sites% KA.tableCursorSnapshot [rootPC,savePC]
def save := rv_sites% KA.tableCursorSnapshot [savePC,biasPC]
def bias := rv_sites% KA.tableCursorSnapshot [biasPC,setupPC]
def setup := rv_sites% KA.tableCursorSnapshot [setupPC,rv_pc% KA.cursorNew [68]]

def checks := ((prologue ++ spill) ++ order) ++ (interval ++ align)
def installOps := ((handle ++ rootOps) ++ save) ++ (bias ++ setup)
def sites := checks ++ installOps
def rows := code sites

theorem size : rows.length = 58 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.New
