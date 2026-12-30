import M0.Code.TableMapImage
import M0.Runtime.Kspace.Table.Cursor.Copy.Code

/-! The first page-size selection for the higher-half direct map.
Do not include the post-map back edge in the first call. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL M0.Early

def entry := Cursor.Copy.returnPC
def savePC := rv_pc% KA.initKernelTable [96]
def checkPC := rv_pc% KA.initKernelTable [101]
def beginPC := rv_pc% KA.initKernelTable [102]
def initPC := rv_pc% KA.initKernelTable [105]
def advancePC := rv_pc% KA.initKernelTable [111]
def putPC := rv_pc% KA.initKernelTable [114]
def passPC := rv_pc% KA.initKernelTable [119]
def callPC := rv_pc% KA.initKernelTable [121]
def returnPC := rv_pc% KA.initKernelTable [123]
def choosePC := rv_pc% KA.initKernelTable [125]
def lessPC := rv_pc% KA.initKernelTable [129]
def levelPC := rv_pc% KA.initKernelTable [130]
def shiftPC := rv_pc% KA.initKernelTable [134]
def comparePC := rv_pc% KA.initKernelTable [135]
def alignPC := rv_pc% KA.initKernelTable [140]
def donePC := rv_pc% KA.initKernelTable [144]
def wrapPC := rv_pc% KA.initKernelTable [145]
def unalignedPC := rv_pc% KA.initKernelTable [550]
def emptyPC := rv_pc% KA.initKernelTable [559]
def exitPC := KA.cursorMap

def reload := rv_sites% KA.tableMapSnapshot [entry,savePC]
def save := rv_sites% KA.tableMapSnapshot [savePC,checkPC]
def check := rv_sites% KA.tableMapSnapshot [checkPC,beginPC]
def beginRange := rv_sites% KA.tableMapSnapshot [beginPC,initPC]
def init := rv_sites% KA.tableMapSnapshot [initPC,advancePC]
def advance := rv_sites% KA.tableMapSnapshot [advancePC,putPC]
def putArgs := rv_sites% KA.tableMapSnapshot [putPC,passPC]
def pass := rv_sites% KA.tableMapSnapshot [passPC,returnPC]
def choose := rv_sites% KA.tableMapSnapshot [choosePC,lessPC]
def less := rv_sites% KA.tableMapSnapshot [lessPC,levelPC]
def level := rv_sites% KA.tableMapSnapshot [levelPC,shiftPC]
def compareSize := rv_sites% KA.tableMapSnapshot [comparePC,alignPC]
def align := rv_sites% KA.tableMapSnapshot [alignPC,donePC]
def shift := rv_row% KA.tableMapSnapshot [shiftPC]

def prepare := ((reload ++ save) ++ check) ++ (beginRange ++ init)
def invoke := (advance ++ putArgs) ++ pass
def probe := (code level ++ [(shiftPC,shift)]) ++ code compareSize
def selectRows := (code choose ++ (probe ++ code less)) ++ code align
def rows := (code prepare ++ selectRows) ++ code invoke

theorem size : rows.length = 51 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap
