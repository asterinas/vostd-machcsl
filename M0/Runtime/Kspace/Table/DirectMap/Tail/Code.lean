import M0.Code.TableMapTailImage
import M0.Runtime.Kspace.Table.DirectMap.Branch.Code

/-! The no-old-entry discriminant skips all destructors and
selects the tail call into Cursor::move_forward. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Tail
open MachCSL M0.Early

def entry := Branch.replaceReturn
def dropPC := rv_pc% KA.cursorMap [74]
def argPC := rv_pc% KA.cursorMap [205]
def popPC := rv_pc% KA.cursorMap [206]
def callPC := rv_pc% KA.cursorMap [219]
def past := rv_pc% KA.cursorMap [221]
def exitPC := KA.moveForward

def test := rv_sites% KA.tableMapTailSnapshot [entry,dropPC]
def arg := rv_sites% KA.tableMapTailSnapshot [argPC,popPC]
def pop := rv_sites% KA.tableMapTailSnapshot [popPC,callPC]
def call := rv_sites% KA.tableMapTailSnapshot [callPC,past]
def sites := (test ++ arg) ++ (pop ++ call)
def rows := code sites

theorem size : rows.length = 19 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Tail
