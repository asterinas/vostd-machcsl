import M0.Code.TableEntryImage
import M0.Runtime.Kspace.Table.DirectMap.Code

/-! Entry to the cursor mapping operation with a present, full-size
page request. The no-page and misalignment branches are excluded. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL M0.Early

def entry := DirectMap.exitPC
def savePC := rv_pc% KA.cursorMap [1]
def rangePC := rv_pc% KA.cursorMap [13]
def absentPC := rv_pc% KA.cursorMap [20]
def levelPC := rv_pc% KA.cursorMap [22]
def factorPC := rv_pc% KA.cursorMap [28]
def shiftPC := rv_pc% KA.cursorMap [35]
def maskPC := rv_pc% KA.cursorMap [36]
def checkPC := rv_pc% KA.cursorMap [38]
def exitPC := rv_pc% KA.cursorMap [46]
def anotherPC := rv_pc% KA.cursorMap [86]
def invalidPC := rv_pc% KA.cursorMap [236]
def emptyPC := rv_pc% KA.cursorMap [247]
def unalignedPC := rv_pc% KA.cursorMap [254]
def shortPC := rv_pc% KA.cursorMap [265]
def largePC := rv_pc% KA.cursorMap [310]

def pushFrame := rv_sites% KA.tableEntrySnapshot [entry,savePC]
def save := rv_sites% KA.tableEntrySnapshot [savePC,rangePC]
def bounds := rv_sites% KA.tableEntrySnapshot [rangePC,absentPC]
def level := rv_sites% KA.tableEntrySnapshot [levelPC,factorPC]
def factor := rv_sites% KA.tableEntrySnapshot [factorPC,shiftPC]
def shift := rv_row% KA.tableEntrySnapshot [shiftPC]
def mask := rv_sites% KA.tableEntrySnapshot [maskPC,checkPC]
def check := rv_sites% KA.tableEntrySnapshot [checkPC,exitPC]

def prefixSites := (pushFrame ++ save) ++ ((bounds ++ level) ++ factor)
def suffixSites := mask ++ check
def rows := (code prefixSites ++ [(shiftPC,shift)]) ++ code suffixSites

theorem size : rows.length = 44 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Enter
