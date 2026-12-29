import M0.Runtime.FrameAllocator.Probe.Code
import M0.Runtime.FrameAllocator.PushFront.Code

namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early

def rows := (Insert.rows ++ Enlist.rows) ++ Probe.rows ++ PushFront.rows

theorem unique : (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.PushChunk
