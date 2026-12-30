import M0.Runtime.Kspace.Table.Cursor.Lock.Code

/-! Four empty cursor guards are initialized before the selected
guard is filled. The drop arm is unreachable because the chosen
discriminant has just been cleared. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL M0.Early

def entry := Cursor.Lock.returnPC
def zeroPC := rv_pc% KA.cursorNew [238]
def indexPC := rv_pc% KA.cursorNew [242]
def testPC := rv_pc% KA.cursorNew [246]
def setPC := rv_pc% KA.cursorNew [251]
def loadPC := rv_pc% KA.cursorNew [254]
def exitPC := rv_pc% KA.cursorNew [263]

def tag := rv_sites% KA.tableCursorSnapshot [entry,zeroPC]
def clear := rv_sites% KA.tableCursorSnapshot [zeroPC,indexPC]
def index := rv_sites% KA.tableCursorSnapshot [indexPC,testPC]
def test := rv_sites% KA.tableCursorSnapshot [testPC,rv_pc% KA.cursorNew [248]]
def write := rv_sites% KA.tableCursorSnapshot [setPC,loadPC]
def load := rv_sites% KA.tableCursorSnapshot [loadPC,exitPC]

def sites := (((tag ++ clear) ++ index) ++ test) ++ (write ++ load)
def rows := code sites

theorem size : rows.length = 24 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.New.Pack
