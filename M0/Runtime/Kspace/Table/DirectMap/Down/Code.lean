import M0.Code.TableDownImage
import M0.Runtime.Kspace.Table.DirectMap.Enter.Code

/-! The descent arm of CursorMut::map. It visits the level comparison
before jumping back to the code that locates the guarded slot. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Down
open MachCSL M0.Early

def entry := Enter.anotherPC
def comparePC := rv_pc% KA.cursorMap [192]
def selectPC := rv_pc% KA.cursorMap [101]
def guardPC := rv_pc% KA.cursorMap [105]
def scalePC := rv_pc% KA.cursorMap [109]
def shiftPC := rv_pc% KA.cursorMap [112]
def indexPC := rv_pc% KA.cursorMap [113]
def exitPC := rv_pc% KA.cursorMap [119]

def init := rv_sites% KA.tableDownSnapshot [entry,rv_pc% KA.cursorMap [95]]
def compareLevel := rv_sites% KA.tableDownSnapshot [comparePC,rv_pc% KA.cursorMap [195]]
def select := rv_sites% KA.tableDownSnapshot [selectPC,guardPC]
def readGuard := rv_sites% KA.tableDownSnapshot [guardPC,scalePC]
def scale := rv_sites% KA.tableDownSnapshot [scalePC,shiftPC]
def shift := rv_sites% KA.tableDownSnapshot [shiftPC,indexPC]
def locate := rv_sites% KA.tableDownSnapshot [indexPC,exitPC]
def sites := ((init ++ compareLevel) ++ (select ++ readGuard)) ++ ((scale ++ shift) ++ locate)
def rows := code sites

theorem size : rows.length = 30 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Down
