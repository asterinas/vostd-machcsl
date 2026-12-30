import M0.Runtime.FrameAllocator.Insertion.Issue

/-! Bind both global ID-reservation sites to the shared checked
AMOADD sequence. Their overflow branches have different offsets. -/
namespace M0.Runtime.FrameAllocator.ListId
open MachCSL M0.Early

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

def globalCode (q : Phase) : Insertion.Issue.Code := ⟨setup q,amo q,check q,failOff q⟩

theorem linked (q : Phase) : Insertion.Issue.Linked (entry q) (globalCode q) := by
  constructor
  · intro s; cases q <;> kernel_rfl
  all_goals cases q <;> first | kernel_rfl | decide +kernel

end M0.Runtime.FrameAllocator.ListId
