import M0.Runtime.Metadata.Callee.Epilogue
import M0.Runtime.Kspace.Cache.Restore.Spec

namespace M0.Runtime.Kspace.Cache.Restore
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {r : RegMap} {s : State}

private theorem checkRun (h : Ready r s) :
    Early.run entry s check imageBank = some (popPC,s) := by
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [PadIntegral.branch (dest := popPC) true (by decide +kernel)
    (by erw [h.off]; rfl) (by kernel_rfl)]
  rfl

private theorem popRun (h : Ready r s) :
    Early.run popPC s pop imageBank = some (exitPC r,⟨Callee.Epilogue.result Next.allocSave r s.regs,s.mem⟩) := by
  exact Callee.Epilogue.run (r := r) (q := s.regs) (size := 48) (slots := Next.allocSave)
    (by kernel_rfl) h.saved h.sp rfl

theorem run (h : Ready r s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC r,t) ∧ Post r s t := by
  refine ⟨_,Early.run_chain (checkRun h) (popRun h),?_,?_,rfl⟩
  · intro k hk
    rw [Callee.Epilogue.regs,ite_eq_left]
    exact (by decide +kernel : ∀ i ∈ ([1,2,8,9,18,19] : List (BitVec 5)),
      i = 2 ∨ i ∈ Next.allocSave.map Prod.fst) k hk
  intro k hk
  rw [Callee.Epilogue.regs,ite_eq_right]
  exact (by decide +kernel : ∀ i : BitVec 5, i ∉ [1,2,8,9,18,19] →
    ¬ (i = 2 ∨ i ∈ Next.allocSave.map Prod.fst)) k hk

end M0.Runtime.Kspace.Cache.Restore
