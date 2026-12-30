import M0.Code.TableUnlockImage
import M0.Runtime.Kspace.Table.DirectMap.Drop.Code
import M0.Runtime.Kspace.Table.Unlock.Spec

/-! DFS release of a guard with a nonempty range of leaf entries.
The child recursion and the range error path have separate PCs. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release
open MachCSL M0.Early

abbrev snapshot := KA.tableUnlockSnapshot
def entryPC := KA.unlockCursor
def startPC := rv_pc% KA.unlockCursor [68]
def finishPC := rv_pc% KA.unlockCursor [84]
def stepPC := rv_pc% KA.unlockCursor [63]
def storePC := rv_pc% KA.unlockCursor [85]
def restorePC := rv_pc% KA.unlockCursor [86]
def head := ((code (rv_sites% snapshot [entryPC,rv_pc% KA.unlockCursor [16]]) ++
  [(rv_pc% KA.unlockCursor [16],rv_row% snapshot [rv_pc% KA.unlockCursor [16]])]) ++
  (code (rv_sites% snapshot [rv_pc% KA.unlockCursor [17],rv_pc% KA.unlockCursor [27]]) ++
  [(rv_pc% KA.unlockCursor [27],rv_row% snapshot [rv_pc% KA.unlockCursor [27]])])) ++
  code (rv_sites% snapshot [rv_pc% KA.unlockCursor [28],rv_pc% KA.unlockCursor [57]])
def body := (rv_sites% snapshot [startPC,rv_pc% KA.unlockCursor [74]]) ++
  (rv_sites% snapshot [stepPC,startPC])
def restore := rv_sites% snapshot [restorePC,rv_pc% KA.unlockCursor [101]]
def tail := Unlock.rows .cursor ++ code restore
def rows := (head ++ code body) ++ tail

theorem size : rows.length = 85 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Release
