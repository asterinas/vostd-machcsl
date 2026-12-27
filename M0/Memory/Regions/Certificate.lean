import M0.Memory.Regions.Result
import MachCSL.URunRW

/-! The evaluator sees arbitrary prior stack bytes and input registers.
Only the sampled ELF and device tree bytes are supplied by the caller. -/
namespace M0.Regions.Search
open MachCSL M0.Bare M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certificate (r : RegMap) (lo gap src ro dt : Bytes) :
    observe returnPC
      ⟨inputs r, work lo gap src (projectRO ro) (projectDT dt)⟩
      program iteratorPC observeIterator =
      some (sharedMem (projectRO ro) (projectDT dt)) := by
  kernel_rfl

end M0.Regions.Search
