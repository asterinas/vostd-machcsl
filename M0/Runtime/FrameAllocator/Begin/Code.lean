import M0.Runtime.FrameAllocator.Start.Code

namespace M0.Runtime.FrameAllocator.Begin

def rows := Take.rows ++ Start.rows

theorem size : rows.length = 65 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Begin
