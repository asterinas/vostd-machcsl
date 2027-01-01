import M0.Runtime.Kspace.Table.Cursor.Lock.Code
import M0.Runtime.Kspace.Table.Cursor.Find.Code

/-! The second comparison in Cursor::new either selects the whole
child or reads a PTE and branches to the missing-entry lock. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL M0.Early

def entry := rv_pc% KA.cursorNew [154]
def samePC := rv_pc% KA.cursorNew [162]
def loadPC := rv_pc% KA.cursorNew [170]
def emptyPC := rv_pc% KA.cursorNew [214]
def takePC := rv_pc% KA.cursorNew [107]
def lockPC := rv_pc% KA.cursorNew [113]
def returnPC := rv_pc% KA.cursorNew [115]
def savePC := rv_pc% KA.cursorNew [117]
def alivePC := rv_pc% KA.cursorNew [118]
def retryPC := rv_pc% KA.cursorNew [119]
def checkPC := rv_pc% KA.cursorNew [126]
def recordPC := rv_pc% KA.cursorNew [127]
def allocPC := rv_pc% KA.cursorNew [133]
def callPC := rv_pc% KA.cursorNew [136]
def afterPC := rv_pc% KA.cursorNew [138]

def compare := rv_sites% KA.tableCursorSnapshot [entry,samePC]
def locate := rv_sites% KA.tableCursorSnapshot [samePC,loadPC]
def read := rv_sites% KA.tableCursorSnapshot [loadPC,rv_pc% KA.cursorNew [174]]
def empty := rv_sites% KA.tableCursorSnapshot [emptyPC,Lock.savePC]
def take := rv_sites% KA.tableCursorSnapshot [takePC,returnPC]
def keep := rv_sites% KA.tableCursorSnapshot [returnPC,savePC]
def save := rv_sites% KA.tableCursorSnapshot [savePC,alivePC]
def alive := rv_row% KA.tableCursorSnapshot [alivePC]
def retry := rv_sites% KA.tableCursorSnapshot [retryPC,checkPC]
def check := rv_sites% KA.tableCursorSnapshot [checkPC,recordPC]
def record := rv_sites% KA.tableCursorSnapshot [recordPC,allocPC]
def send := rv_sites% KA.tableCursorSnapshot [allocPC,afterPC]

def probeRows := code (compare ++ locate ++ read ++ empty)
def aliveRows := [(alivePC,alive)]
def validateRows := ((code (keep ++ save) ++ aliveRows) ++ code retry) ++ code check
def dispatchRows := code (record ++ send)
def extra := probeRows ++ code take ++ validateRows ++ dispatchRows

theorem size : extra.length = 53 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Child
