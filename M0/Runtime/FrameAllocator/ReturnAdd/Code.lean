import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Add.Code
import M0.Code.Project

/-! The disabled-interrupt exit of add_free_memory. The two CSR
restore blocks are skipped only after checking the saved bits. -/
namespace M0.Runtime.FrameAllocator.ReturnAdd
open MachCSL M0.Early

def entry := rv_next% Add.entry [145]
def releasePC := rv_next% entry [4]
def testPC := rv_next% entry [10]
def popPC := rv_next% entry [13]
def exitPC := Feed.returnPC

def publish := rv_sites% KA.allocatorSnapshot [entry,releasePC]
def release := rv_sites% KA.allocatorSnapshot [releasePC,rv_next% releasePC [2]]
def checks := rv_sites% KA.allocatorSnapshot [rv_next% releasePC [2],rv_next% entry [8]] ++ rv_sites% KA.allocatorSnapshot [testPC,rv_next% testPC [1]]
def pop := rv_sites% KA.allocatorSnapshot [popPC,rv_next% popPC [15]]
def sites := (publish ++ release ++ checks) ++ pop
def rows := Early.code sites

theorem size : rows.length = 24 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.ReturnAdd
