import M0.Code.Advance
import M0.Runtime.FrameAllocator.Probe.Existing.Spec
import M0.Runtime.FrameAllocator.Probe.Hit

namespace M0.Runtime.FrameAllocator.Probe.Existing
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata
open PadIntegral (branch)

private def compareOps := rv_ops% compare

theorem skip {s t : State} {id : PAddr} {k : Nat} (checked : Checked s t k id id true) :
    Early.run comparePC t compare imageBank = some (exitPC,t) := by
  obtain ⟨_,ne,current⟩ := checked.compared rfl
  have reject : bcond .BEQ (t.regs.get 11) (t.regs.get 12) = false := by
    rw [current]
    exact beq_eq_false_iff_ne.mpr ne
  apply Instruction.link (ops := compareOps) (by kernel_rfl)
  unfold compareOps
  erw [branch (dest := (rv_next% entry [27])) false (by decide +kernel) (by exact reject) (by kernel_rfl),
    Steps.jump exitPC]
  rfl

end M0.Runtime.FrameAllocator.Probe.Existing
