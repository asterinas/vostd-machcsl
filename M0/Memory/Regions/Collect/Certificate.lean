import M0.Memory.Regions.Collect.Result
import MachCSL.URunRW

/-! Kernel reduction checks the parser's final DTB calls, placement of
the two additional records and the transfer to into_non_overlapping. -/
namespace M0.Regions.Collect
open MachCSL M0.Bare M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certificate (r : RegMap) (lo dst gap src ro dt : Bytes) :
    observe Reserved.cut9.pc (start r lo dst gap src ro dt)
      program KA.normalizeRegions observeRegions = some (shared (projectRO ro) (projectDT dt)) := by
  kernel_rfl

end M0.Regions.Collect
