import M0.Code.Project
import M0.Runtime.Kspace.Pool.Return.Spec
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Callee.Epilogue

/-! Incrementing the signed borrow word from −1 to zero releases the
pool. The following loads use precisely the prologue's eight saved
slots. The returned PC comes from the restored ra. -/
namespace M0.Runtime.Kspace.Pool.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

private def forwarded (q : RegMap) :=
  let saved := (q.set 10 (-1)).set 12 0
  (saved.set 10 (q.get 19)).set 11 (q.get 20)

private def result (r q : RegMap) :=
  (Finish.restored r (forwarded q) Save.slots).set 2 (r.get 2)

variable {r : RegMap} {s : State} {pool : PAddr}

private theorem dropRun (h : Ready r s pool) :
    Early.run entry s drop imageBank =
      some (popPC,⟨forwarded s.regs,put (physical pool) 8 0 s.mem⟩) := by
  apply Instruction.link (ops := rv_ops% drop) (by kernel_rfl)
  erw [Segment.deref h.held h.ptr,Steps.addi 0 (by kernel_rfl),
    move (s.regs.get 19),move (s.regs.get 20),
    Segment.store (op := .sd) h.held.1 ⟨_,h.held.2⟩ 0 (by
      change s.regs.get 21 + 0#64 = pool
      rw [BitVec.add_zero,h.ptr])]
  rfl

private theorem popRun (h : Ready r s pool) :
    Early.run popPC ⟨forwarded s.regs,put (physical pool) 8 0 s.mem⟩ pop imageBank =
      some (exitPC r,⟨result r s.regs,put (physical pool) 8 0 s.mem⟩) := by
  have live : ∀ c ∈ Save.slots,
      PadIntegral.Read imageBank (put (physical pool) 8 0 s.mem)
        ((forwarded s.regs).get 2 + c.2.signExtend 64) 8 (r.get c.1) := by
    intro c hit
    exact ⟨(h.saved c hit).1,other (h.saved c hit).2 (h.disjoint c hit) _⟩
  have sp : (forwarded s.regs).get 2 +
      (-frameShift : BitVec 12).signExtend 64 = r.get 2 := by
    change s.regs.get 2 + _ = _
    rw [h.sp,BitVec.add_assoc,show (frameShift : PAddr) + (-frameShift : BitVec 12).signExtend 64 = 0#64
      by kernel_rfl,BitVec.add_zero]
  exact Callee.Epilogue.run (r := r) (q := forwarded s.regs) (size := -frameShift)
    (slots := Save.slots) (by kernel_rfl) live sp rfl

theorem run (h : Ready r s pool) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC r,t) ∧ Post r s t pool := by
  refine ⟨_,run_chain (dropRun h) (popRun h),rfl,rfl,rfl,?_,?_,same ⟨_,h.held.2⟩ 0,
    Writes.store ..⟩
  all_goals
    intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  · rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.Kspace.Pool.Return
