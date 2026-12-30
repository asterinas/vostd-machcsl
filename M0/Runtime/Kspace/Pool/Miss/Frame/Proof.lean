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

variable {s : State}

def checkOps (pc : PAddr) (off : BitVec 13) : List Instruction :=
  [⟨pc+28,pc+30,.core (.simple (.add 9 0 11))⟩,
   ⟨pc+30,pc+34,.core (.simple (.branch .BNE 11 0 off))⟩]

/-- The branch is checked relative to the actual call target. The caller
supplies the frame layout independently of the list capacity. -/
theorem runAt {pc dest base : PAddr} {size : BitVec 12} {push test : List Site}
    (off : BitVec 13) (decoded : push.map Site.instruction = Callee.Frame.pushOps size pc)
    (branch : test.map Site.instruction = checkOps pc off)
    (even : dest.toNat % 2 = 0) (target : pc+30+off.signExtend 64 = dest)
    (sp : s.regs.get 2 + (-size).signExtend 64 = base)
    (frame : Callee.Frame.Layout size base) (space : Metadata.Borrow.Walk.StackSpace s.mem)
    (nz : s.regs.get 11 ≠ 0) :
    ∃ t, Early.run pc s (push ++ test) imageBank = some (dest,t) ∧ Post s t base size := by
  refine ⟨(Callee.Frame.pushed size base s).set 9 (s.regs.get 11),?_,rfl,rfl,?_,
    Callee.Frame.saved space frame,Callee.Frame.footprint s frame⟩
  · apply Early.run_chain (Callee.Frame.run decoded sp space frame)
    apply Instruction.link branch
    unfold checkOps
    have taken : bcond .BNE (s.regs.get 11) 0 = true := bne_iff_ne.mpr nz
    erw [PadIntegral.move (s.regs.get 11),PadIntegral.branch true even taken target]
    rfl
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [State.set,Callee.Frame.pushed,RegMap.get,RegMap.set,
    ite_eq_right hk.1,ite_eq_right hk.2]

theorem run (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t :=
  runAt (push := prologue) (test := check) 0x16a (by kernel_rfl) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (congrArg (· + Miss.frameShift) h.sp)
    layout h.framed.space h.order

end M0.Runtime.Kspace.Pool.Miss.Frame
