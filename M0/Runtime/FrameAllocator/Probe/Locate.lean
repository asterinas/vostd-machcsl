import M0.Runtime.FrameAllocator.Probe.Rank
import M0.Runtime.FrameAllocator.Insert.Proof
import M0.Runtime.FrameAllocator.Insertion.Lookup

/-! Bind the global XOR lookup and buddy tag load to the common
probe sequence. The preceding order-31 guard remains distinct. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL M0.Early Metadata Metadata.Borrow Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def globalCode : Insertion.Inspect.Code := ⟨locate,status,ptr,tag,check⟩

theorem linked : Insertion.Inspect.Linked Insert.entry globalCode := by
  constructor <;> first | kernel_rfl | decide +kernel

end M0.Runtime.FrameAllocator.Probe
