import MachCSL.Reference
import MachCSL.TsoMem

/-! The concrete address bounds used by the linked M0 trace. -/
namespace M0
open MachCSL

theorem referenceBase : ramBase = 0x80000000 := rfl
theorem referenceLimit : ramEnd = 0x88000000 := rfl

end M0
