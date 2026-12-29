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

def window : Binary.Snapshot :=
  [⟨entry.toNat,8,0xe60505e303449513⟩,
   ⟨testPC.toNat,110,0x5993a005498904c1e42600848b1306e68493992a08a63d83000386970002561702091513101609139caa01010637020c9513f0f60c939c2a0f0f1637020c151333360c139baa33333637020b95131ad155550b93020a1a93555555374a05e84a140409631a0518638d61157d6505⟩]

def align := rv_sites% window [entry,entry+8]
def testSize := rv_sites% window [testPC,savePC]
def save := rv_sites% window [savePC,setupPC]
def setup := rv_sites% window [setupPC,readPC]
def configure := rv_sites% window [readPC,basePC]
def start := rv_sites% window [basePC,testPC+108]
def sites := align ++ testSize ++ save ++ setup ++ configure ++ start
def rows := code sites

theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Split
