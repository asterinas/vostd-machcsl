import M0.Runtime.Kspace.Pool.LocalReturn.Spec

/-! No bound on the caller return PC or allocator depth is needed.
Link the decoded tag and restore instructions to the shared rule. -/
namespace M0.Runtime.Kspace.Pool.LocalReturn
open MachCSL M0.Early Allocation Metadata

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

theorem execute {s : State} {r : RegMap} (success : Bool) (h : Ready s r) :
    ∃ t, Early.run (entry success) s (sites success) imageBank =
      some (jumpPc (r.get 1),t) ∧ Post success s r t := by
  apply ChunkReturn.runAt (tag := tag success) (pop := Miss.Return.pop)
    (size := Miss.Frame.frameSize) _ _ _ h.saved h.sp
  · rw [BitVec.add_assoc,show (Miss.frameShift : PAddr) + Miss.Frame.frameSize.signExtend 64 = 0#64
      by kernel_rfl,BitVec.add_zero]
  · rfl
  · cases success <;> kernel_rfl
  · cases success <;> decide +kernel
  · cases success <;> kernel_rfl

end M0.Runtime.Kspace.Pool.LocalReturn
