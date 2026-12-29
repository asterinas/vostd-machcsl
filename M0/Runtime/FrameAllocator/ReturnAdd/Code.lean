import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Add.Code
import M0.Code.Project

/-! The disabled-interrupt exit of add_free_memory. The two CSR
restore blocks are skipped only after checking the saved bits. -/
namespace M0.Runtime.FrameAllocator.ReturnAdd
open MachCSL M0.Early

def entry := Add.entry + 0x1ba
def releasePC := entry + 12
def testPC := entry + 30
def popPC := entry + 40
def exitPC := Feed.returnPC

def publish := rv_sites% KA.allocatorSnapshot [entry,releasePC]
def release := rv_sites% KA.allocatorSnapshot [releasePC,releasePC+8]
def checks := rv_sites% KA.allocatorSnapshot [releasePC+8,entry+24] ++ rv_sites% KA.allocatorSnapshot [testPC,testPC+4]
def pop := rv_sites% KA.allocatorSnapshot [popPC,popPC+30]
def sites := (publish ++ release ++ checks) ++ pop
def rows := Early.code sites

theorem size : rows.length = 24 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.ReturnAdd
