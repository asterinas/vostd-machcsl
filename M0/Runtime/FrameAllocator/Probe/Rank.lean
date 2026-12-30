import M0.Code.Advance
import M0.Runtime.FrameAllocator.Probe.Spec
import M0.Runtime.FrameAllocator.Insertion.Rank

/-! Order zero uses the set base, orders 1 through 30 use a scaled
index, and order 31 goes straight to insertion. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow
open Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

variable {s t : State} {lo : PAddr} {k : Nat}

def globalRank : Insertion.Rank.Code :=
  ⟨entry,rankPC,rv_next% rankPC [3],locatePC,exitPC,31,true,test,rank,selectPool⟩

theorem rankLinked : Insertion.Rank.Linked globalRank := by
  constructor <;> first | kernel_rfl | decide +kernel

theorem rankInputs (h : Inputs s lo k) : Insertion.Rank.Inputs s Buddy.set k globalRank.top :=
  ⟨h.order,h.pool,h.set,h.small⟩

end M0.Runtime.FrameAllocator.Probe
