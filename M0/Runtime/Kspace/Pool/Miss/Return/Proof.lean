import M0.Code.Project
import M0.Runtime.Kspace.Pool.Miss.Return.Spec
import M0.Runtime.Metadata.Callee.Pop

/-! Return the empty result before restoring the saved registers.
The caller tests only the discriminant and skips the balancing path. -/
namespace M0.Runtime.Kspace.Pool.Miss.Return
open MachCSL M0.Early M0.Mapped Allocation
open Metadata.Callee.Frame (restored restored_regs restoreOps restore)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

private def result (q : RegMap) := (q.set 10 0).set 11 (q.get 19)
private def ops : List Instruction := rv_ops% empty

private theorem empty_run (s : State) :
    Early.run entry s empty imageBank = some (popPC,⟨result s.regs,s.mem⟩) := by
  apply Instruction.link (ops := ops) (by kernel_rfl)
  unfold ops
  erw [PadIntegral.literal 0,PadIntegral.move (s.regs.get 19)]
  rfl

theorem popDecoded : pop.map Site.instruction = restoreOps Frame.frameSize popPC := by
  kernel_rfl

private theorem test_run (q : RegMap) (m : Memory) (zero : q.get 10 = 0) :
    Early.run Order.returnPC ⟨q,m⟩ test imageBank = some (exitPC,⟨q.set 19 1,m⟩) := by
  have check : Early.run Order.returnPC ⟨q.set 10 0,m⟩ test imageBank =
      some (exitPC,⟨(q.set 10 0).set 19 1,m⟩) := by kernel_rfl
  rwa [set_known q _ _ zero] at check

theorem run {s : State} {r : RegMap} (h : Ready s r) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s r t := by
  let q := result s.regs
  have ret : Early.run popPC ⟨q,s.mem⟩ pop imageBank =
      some (Order.returnPC,⟨restored Frame.frameSize r q,s.mem⟩) :=
    restore popDecoded h.saved (show q.get 2 = Miss.stack from h.sp)
      (by rw [h.stack]; decide +kernel) (by rw [h.ret]; decide +kernel)
  have done := test_run (restored Frame.frameSize r q) s.mem rfl
  have old := restored_regs Frame.frameSize r q
  refine ⟨_,run_chain (run_chain (empty_run s) ret) done,rfl,rfl,
    (old 2 (by decide)).trans h.stack,rfl,?_,rfl⟩
  intro k hk
  have present : ∀ i ∈ ([1,2,8,9,18,20,21,22,23,24,25,26,27] : List (BitVec 5)),
      i ≠ 19 ∧ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  obtain ⟨ne,mem⟩ := present k hk
  refine Eq.trans ?_ (old k mem)
  simp only [RegMap.get,RegMap.set,ite_eq_right ne]

end M0.Runtime.Kspace.Pool.Miss.Return
