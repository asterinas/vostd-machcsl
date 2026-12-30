import M0.Runtime.FrameAllocator.Insert.Spec
import M0.Runtime.FrameAllocator.Insertion.Entry

/-! Check the global monomorphization at its boot stack depth. -/
namespace M0.Runtime.FrameAllocator.Insert
open MachCSL M0.Early Metadata Metadata.Borrow Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

def globalCode : Insertion.Entry.Code := ⟨push,setup,shiftRow,check,resume,0x22c,0x24a⟩

theorem linked : Insertion.Entry.Linked entry globalCode := by
  constructor <;> first | kernel_rfl | decide +kernel

theorem stack : Insertion.Stack sp := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

variable {s : State} {lo : PAddr} {k : Nat}

theorem inputs (h : Ready s lo k) : Insertion.Entry.Ready s lo Buddy.set sp k :=
  ⟨by rw [h.spAt]; rfl,h.set,h.base,h.order,h.small,h.aligned,h.space,stack⟩

end M0.Runtime.FrameAllocator.Insert
