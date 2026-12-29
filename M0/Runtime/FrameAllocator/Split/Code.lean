import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Add.Code

/-! Check the range and prepare the constants for OSDK's chunk loop.
The linked layout branches back to the shared size checks after
selecting the primary CPU's counter. -/
namespace M0.Runtime.FrameAllocator.Split
open MachCSL M0.Bare M0.Early

def entry := Add.exitPC
def testPC := Add.entry + 0x7c
def savePC := testPC + 14
def setupPC := testPC + 16
def readPC := testPC + 86
def basePC := testPC + 100
def loopPC := Add.entry + 0x106

def align := rv_sites% KA.allocatorSnapshot [entry,entry+8]
def testSize := rv_sites% KA.allocatorSnapshot [testPC,savePC]
def save := rv_sites% KA.allocatorSnapshot [savePC,setupPC]
def setup := rv_sites% KA.allocatorSnapshot [setupPC,readPC]
def configure := rv_sites% KA.allocatorSnapshot [readPC,basePC]
def start := rv_sites% KA.allocatorSnapshot [basePC,testPC+108]
def sites := align ++ testSize ++ save ++ setup ++ configure ++ start
def rows := code sites

theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Split
