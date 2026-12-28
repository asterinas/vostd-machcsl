import M0.Memory.Regions.Tag
import M0.Memory.Regions.DramResult

/-! A symbolic stack and the two DTB input samples suffice for all 336
instructions, including the branch on the reservation iterator tag. -/
namespace M0.Regions.Dram
open MachCSL M0.Bare M0.Early

set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

theorem certificate (r : RegMap) (lo dst gap src ro dt : Bytes) :
    observe Search.iteratorPC (start r lo dst gap src ro dt) program endPC observeDram =
      some (sharedMem ro (project dt)) := by
  unfold observe
  rw [through_tag]
  kernel_rfl

end M0.Regions.Dram
