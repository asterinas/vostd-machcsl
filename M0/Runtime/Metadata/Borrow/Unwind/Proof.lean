import M0.Runtime.Metadata.Borrow.Unwind.Spec
import M0.Runtime.PadIntegral.Steps

/-! After each nonleaf store, rejoin the cursor loop. The L3 pointer
has one more entry, while the root pointer is already in slot 511. -/
namespace M0.Runtime.Metadata.Borrow.Unwind
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation

theorem increment (s : State) (done : Bool)
    (more : (s.regs.get 19 + 8 == s.regs.get 20) = done) :
    Early.run jumpPC s edgeSites imageBank =
      some ((if done then Skip.exitPC else Walk.loadPC),last s) := by
  apply Early.run_chain (show Early.run jumpPC s jumpSites imageBank =
    some (Skip.advancePC,s) by kernel_rfl)
  apply Instruction.link (ops := Skip.ops.drop 3) (by kernel_rfl)
  simp only [Skip.ops,List.drop_succ_cons,List.drop_zero]
  erw [PadIntegral.core 19 (s.regs.get 19 + 8) (by
      simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    PadIntegral.branch (dest := Skip.exitPC) done (by decide +kernel) (by exact more)
      (by kernel_rfl)]
  rfl

theorem toLast {t : State} (pos : t.regs.get 19 = Walk.cursorAt KA.bootL3 510)
    (stop : t.regs.get 20 = Walk.cursorAt KA.bootL3 512) (test : t.regs.get 21 = 1) :
    Early.run jumpPC t edgeSites imageBank = some (Walk.loadPC,last t) ∧
    Skip.ReadyAt true imageBank (last t) 0 ∧ Skip.address (last t) = KA.bootL3 + 0xff8 := by
  have addr : (last t).regs.get 19 = Walk.cursorAt KA.bootL3 511 := by
    change t.regs.get 19 + 8 = _
    rw [pos]
    decide +kernel
  have limit : (last t).regs.get 20 = Walk.cursorAt KA.bootL3 512 := stop
  refine ⟨increment t false (by rw [pos,stop]; decide +kernel),⟨?_,test,by decide +kernel,?_⟩,?_⟩
  · rw [addr]
    decide +kernel
  · rw [addr,limit]
    decide +kernel
  rw [Skip.address,addr]
  decide +kernel

theorem Slots.ready {t : State} {r : RegMap} (h : Slots r t.mem)
    (sp : t.regs.get 2 = r.get 2 + (-96)) : Finish.Ready r t := by
  refine ⟨sp,?_⟩
  rw [sp]
  exact h

end M0.Runtime.Metadata.Borrow.Unwind
