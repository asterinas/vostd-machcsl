import M0.DeviceTree.Arguments.ArgsResult
import MachCSL.URunRW

/-! The 25,610-step computation is reduced inside Lean's kernel. -/

namespace M0.Args

open MachCSL M0.Bare M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem certificate (r : RegMap) (stack ro dt : Bytes) :
    observe chosenReturn
      ⟨entryRegs r, startMem (chosenStack stack) (projectRO ro) (projectDT dt)⟩
      program returnPC observeArgs =
      some (sharedMem (projectRO ro) (projectDT dt)) := by
  kernel_rfl

end M0.Args
