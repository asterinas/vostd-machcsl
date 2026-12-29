import M0.Runtime.FrameAllocator.PushChunk.Code
import M0.Runtime.FrameAllocator.Probe.Existing.Code
import M0.Runtime.FrameAllocator.PushFront.More.Code

namespace M0.Runtime.FrameAllocator.PushChunk.More
open MachCSL M0.Early

/-- Seven additional PCs suffice for a different-tag comparison and
    a push that updates the previous head. -/
def extra := Probe.Existing.rows ++ PushFront.More.extra
def rows := PushChunk.rows ++ extra

theorem size : rows.length = 153 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.PushChunk.More
