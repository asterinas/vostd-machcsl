import M0.Runtime.Kspace.Pool.Miss.Frame.Spec
import M0.Runtime.Kspace.Pool.Save.Spec
import M0.Code.Project

/-! Reuse the common callee prologue on the decoded frame size, then
copy a1 to s1 and prove the BNE target for every nonzero order. -/
namespace M0.Runtime.Kspace.Pool.Miss.Frame
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem layout : Callee.Frame.Layout frameSize Miss.stack := by constructor <;> decide +kernel
theorem decoded : prologue.map Site.instruction = Callee.Frame.pushOps frameSize entry := by kernel_rfl

def result (s : State) := (Callee.Frame.pushed frameSize Miss.stack s).set 9 (s.regs.get 11)

variable {s : State}

theorem execute (h : Ready s) :
    Early.run entry s sites imageBank = some (exitPC,result s) := by
  have push : Early.run entry s prologue imageBank =
      some (copyPC,Callee.Frame.pushed frameSize Miss.stack s) :=
    Callee.Frame.run decoded (congrArg (· + Miss.frameShift) h.sp) h.framed.space layout
  have test : bcond .BNE (s.regs.get 11) 0 = true := bne_iff_ne.mpr h.order
  apply Early.run_chain push
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 11),
    PadIntegral.branch (dest := exitPC) true (by decide +kernel) test (by kernel_rfl)]
  rfl

theorem run (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t := by
  refine ⟨_,execute h,rfl,rfl,?_,Callee.Frame.saved h.framed.space layout,
    Callee.Frame.footprint s layout⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [result,State.set,Callee.Frame.pushed,RegMap.get,RegMap.set,
    ite_eq_right hk.1,ite_eq_right hk.2]

end M0.Runtime.Kspace.Pool.Miss.Frame
