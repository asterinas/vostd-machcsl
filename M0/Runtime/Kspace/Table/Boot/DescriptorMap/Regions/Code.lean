import M0.Code.TableCursorImage
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Code

/-! Load the published early-memory map, then scan for the first
kernel row. The absent-row exit points to the caller's unwrap failure. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL M0.Early

def entry := Drop.nextPC
def testPC := rv_pc% KA.initKernelTable [330]
def countPC := rv_pc% KA.initKernelTable [331]
def zeroPC := rv_pc% KA.initKernelTable [334]
def initPC := rv_pc% KA.initKernelTable [335]
def loopPC := rv_pc% KA.initKernelTable [340]
def nextPC := rv_pc% KA.initKernelTable [342]
def absentPC := rv_pc% KA.initKernelTable [345]
def foundPC := rv_pc% KA.initKernelTable [349]
def overPC := rv_pc% KA.initKernelTable [544]
def unreadyPC := rv_pc% KA.initKernelTable [566]

def loadFlag := rv_sites% KA.tableDescriptorSnapshot [entry,testPC]
def test := rv_sites% KA.tableDescriptorSnapshot [testPC,countPC]
def measure := rv_sites% KA.tableDescriptorSnapshot [countPC,zeroPC]
def zero := rv_sites% KA.tableDescriptorSnapshot [zeroPC,initPC]
def init := rv_sites% KA.tableDescriptorSnapshot [initPC,loopPC]
def inspect := rv_sites% KA.tableDescriptorSnapshot [loopPC,nextPC]
def step := rv_sites% KA.tableDescriptorSnapshot [nextPC,absentPC]

def sites := (((loadFlag ++ test) ++ measure) ++ zero) ++ (init ++ (inspect ++ step))
def rows := code sites
def target (n i : Nat) := if i < n then foundPC else absentPC

theorem size : rows.length = 22 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def calcPC := rv_pc% KA.initKernelTable [355]
def storePC := rv_pc% KA.initKernelTable [359]
def sizePC := rv_pc% KA.initKernelTable [361]
def gigaPC := rv_pc% KA.initKernelTable [362]
def smallPC := rv_pc% KA.initKernelTable [364]
def fourthPC := rv_pc% KA.initKernelTable [368]
def thirdPC := rv_pc% KA.initKernelTable [370]
def setupPC := rv_pc% KA.initKernelTable [371]
def callPC := rv_pc% KA.initKernelTable [377]
def returnPC := rv_pc% KA.initKernelTable [379]
def exitPC := KA.cursorNew
def location := rv_addr% KA.tableDescriptorSnapshot [setupPC,rv_pc% KA.initKernelTable [374]]

def fetch := rv_sites% KA.tableDescriptorSnapshot [foundPC,calcPC]
def compareSpan := rv_sites% KA.tableDescriptorSnapshot [calcPC,storePC]
def store := rv_sites% KA.tableDescriptorSnapshot [storePC,sizePC]
def check := rv_sites% KA.tableDescriptorSnapshot [sizePC,gigaPC]
def giga := rv_sites% KA.tableDescriptorSnapshot [gigaPC,smallPC]
def small := rv_sites% KA.tableDescriptorSnapshot [smallPC,fourthPC]
def fourth := rv_sites% KA.tableDescriptorSnapshot [fourthPC,thirdPC]
def third := rv_sites% KA.tableDescriptorSnapshot [thirdPC,setupPC]
def setup := rv_sites% KA.tableDescriptorSnapshot [setupPC,returnPC]

def prepare := (fetch ++ compareSpan) ++ store
def choices := check ++ (giga ++ ((small ++ fourth) ++ third))
def cursorSites := prepare ++ (choices ++ setup)
def cursorRows := code cursorSites
def kernelRows := rows ++ cursorRows

theorem kernelSize : kernelRows.length = 52 ∧ (kernelRows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
