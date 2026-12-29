import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Iterator.Code
import M0.Runtime.FrameAllocator.Feed.Code

/-! After the trait call, rebuild the scratch-register constants and
advance past the empty second slot of the innermost iterator. -/
namespace M0.Runtime.FrameAllocator.Resume
open MachCSL M0.Early

def entry := Feed.returnPC

def reset := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [11]]
def added := reset ++ Iterator.exhausted
def extraRows := Early.code added
def sites := added ++ Iterator.sites
def rows := Early.code sites

theorem size : extraRows.length = 13 ∧ rows.length = 108 ∧
    (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Resume
