import M0.Code.TableLoopImage
import M0.Runtime.Kspace.Table.Guard.Code

/-! Save the root descriptor once. Every iteration then loads an entry
through the direct map and prepares a mutable stack argument. -/
namespace M0.Runtime.Kspace.Table.Enter
open MachCSL M0.Early

def entry := Guard.returnPC
def loopPC := rv_pc% KA.newKernelTable [59]
def loadPC := rv_pc% KA.newKernelTable [64]
def savePC := rv_pc% KA.newKernelTable [65]
def callPC := rv_pc% KA.newKernelTable [71]
def resumePC := rv_pc% KA.newKernelTable [73]
def exitPC := KA.tableAllocEntry

def setup := rv_sites% KA.tableLoopSnapshot [entry,loopPC]
def lookup := rv_sites% KA.tableLoopSnapshot [loopPC,loadPC]
def readPte := rv_sites% KA.tableLoopSnapshot [loadPC,savePC]
def collect := rv_sites% KA.tableLoopSnapshot [savePC,resumePC]
def body := code lookup ++ code readPte ++ code collect
def rows := code setup ++ body

theorem size : rows.length = 19 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Enter
