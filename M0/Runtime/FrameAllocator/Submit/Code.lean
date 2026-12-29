import M0.Runtime.FrameAllocator.Feed.Code
import M0.Runtime.FrameAllocator.Iterator.Code

/-! The first usable region is passed to the frame allocator logger.
The checked code set includes all iterator choices. -/
namespace M0.Runtime.FrameAllocator.Submit
open MachCSL M0.Early

def entry := Start.loopPC
def exitPC := Feed.Log.entry
def sites := Find.sites ++ Low.sites ++ Iterator.sites
def rows := Early.code sites

theorem linked : Iterator.exitPC = exitPC := by kernel_rfl

theorem size : rows.length = 145 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Submit
