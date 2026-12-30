import M0.Runtime.Kspace.Pool.GlobalReturn.Spec
import M0.Runtime.Metadata.Scan.Route

/-! Check both discriminants and the fall-through or jump to the
payload move. The active stack words determine the return registers. -/
namespace M0.Runtime.Kspace.Pool.GlobalReturn
open MachCSL M0.Early Allocation Metadata

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

theorem runAt (success : Bool) {s : State} {r : RegMap} {sp ret : PAddr}
    (saved : Callee.Frame.Saved Miss.Frame.frameSize sp r s.mem)
    (ptr : s.regs.get 2 = sp) (origin : sp = r.get 2 + Miss.frameShift)
    (ra : jumpPc (r.get 1) = ret) :
    ∃ t, Early.run (entry success) s (sites success) imageBank = some (ret,t) ∧
      Post success s r t := by
  apply ChunkReturn.runAt (tag := tag success) (pop := pop)
    (size := Miss.Frame.frameSize) (sp := sp) _ _ _ saved ptr
  · rw [origin,BitVec.add_assoc,show (Miss.frameShift : PAddr) + Miss.Frame.frameSize.signExtend 64 = 0#64
      by kernel_rfl,BitVec.add_zero]
  · exact ra
  · cases success <;> kernel_rfl
  · cases success <;> decide +kernel
  · cases success <;> kernel_rfl

theorem run (success : Bool) {s : State} {r : RegMap} (h : Ready s r) :
    ∃ t, Early.run (entry success) s (sites success) imageBank = some (exitPC,t) ∧
      Post success s r t :=
  runAt success h.saved h.sp rfl (by rw [h.ret]; kernel_rfl)

theorem route (success : Bool) {s : State} {r : RegMap} (h : Ready s r) :
    ∃ t, Route allSites (entry success) s exitPC t ∧ Post success s r t := by
  obtain ⟨t,exec,done⟩ := run success h
  refine ⟨t,(Route.exactRun exec).grow ?_,done⟩
  intro i hi
  cases success <;> simp only [sites,tag,allSites,Bool.false_eq_true,ite_true,ite_false,
    List.mem_append] at hi ⊢ <;> grind

end M0.Runtime.Kspace.Pool.GlobalReturn
