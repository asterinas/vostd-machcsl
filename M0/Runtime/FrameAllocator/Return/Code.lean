import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Find.Code

/-! End of frame::allocator::init. Eight LDs use full-width offsets,
five C.LDSP instructions complete the restore, then SP and RA return. -/
namespace M0.Runtime.FrameAllocator.Return
open MachCSL M0.Early

def entry := Find.stop
def exitPC := Take.returnPC

def sites := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [15]]
def rows := Early.code sites

theorem size : rows.length = 15 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Return
