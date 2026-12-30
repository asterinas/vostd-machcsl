import M0.Runtime.Kspace.Table.DirectMap.Release.Code

/-! The descriptor byte is outside the stack image. The register
shift also uses a separate mapped step. The remaining runs reuse the
same checked rows as the static DFS release window. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL M0.Early

def savePC := rv_pc% KA.unlockCursor [14]
def levelPC := rv_pc% KA.unlockCursor [16]
def testPC := rv_pc% KA.unlockCursor [17]
def shiftPC := rv_pc% KA.unlockCursor [27]
def offsetPC := rv_pc% KA.unlockCursor [28]
def roundPC := rv_pc% KA.unlockCursor [32]
def comparePC := rv_pc% KA.unlockCursor [37]
def indexPC := rv_pc% KA.unlockCursor [38]
def basePC := rv_pc% KA.unlockCursor [43]
def limitPC := rv_pc% KA.unlockCursor [50]
def endPC := rv_pc% KA.unlockCursor [57]
def panicPC := rv_pc% KA.unlockCursor [108]

def prologue := rv_sites% snapshot [entryPC,savePC]
def save := rv_sites% snapshot [savePC,levelPC]
def levelRow := rv_row% snapshot [levelPC]
def test := rv_sites% snapshot [testPC,shiftPC]
def shift := rv_row% snapshot [shiftPC]
def offset := rv_sites% snapshot [offsetPC,roundPC]
def roundUp := rv_sites% snapshot [roundPC,comparePC]
def compareSite := rv_sites% snapshot [comparePC,indexPC]
def index := rv_sites% snapshot [indexPC,basePC]
def locate := rv_sites% snapshot [basePC,limitPC]
def limits := rv_sites% snapshot [limitPC,endPC]

def before := prologue ++ save
def rangeSites := (offset ++ roundUp) ++ compareSite
def enterSites := (index ++ locate) ++ limits
def after := rangeSites ++ enterSites
def prefixRows := (code before ++ [(levelPC,levelRow)]) ++ (code test ++ [(shiftPC,shift)])

theorem rowsEq : prefixRows ++ code after = Release.head := by kernel_rfl

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
