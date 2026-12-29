import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Add.Code

/-! Check the range and prepare the constants for OSDK's chunk loop.
The linked layout branches back to the shared size checks after
selecting the primary CPU's counter. -/
namespace M0.Runtime.FrameAllocator.Split
open MachCSL M0.Bare M0.Early

def entry := Add.exitPC
def testPC := rv_next% Add.entry [44]
def savePC := rv_next% testPC [5]
def setupPC := rv_next% testPC [6]
def readPC := rv_next% testPC [26]
def basePC := rv_next% testPC [30]
def loopPC := rv_next% Add.entry [88]

def align := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [2]]
def testSize := rv_sites% KA.allocatorSnapshot [testPC,savePC]
def save := rv_sites% KA.allocatorSnapshot [savePC,setupPC]
def setup := rv_sites% KA.allocatorSnapshot [setupPC,readPC]
def configure := rv_sites% KA.allocatorSnapshot [readPC,basePC]
def start := rv_sites% KA.allocatorSnapshot [basePC,rv_next% testPC [34]]
def sites := align ++ testSize ++ save ++ setup ++ configure ++ start
def rows := code sites

theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Split
