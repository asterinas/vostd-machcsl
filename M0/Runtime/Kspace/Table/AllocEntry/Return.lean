import M0.Runtime.Kspace.Table.AllocEntry.Layout
import M0.Runtime.Metadata.Callee.Epilogue
import M0.Code.Project

/-! Both early exits and successful publication execute the same
return sequence. Neither the option tag nor the child is fixed. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s : State} {r : RegMap} {d : Nat}

def copied (s : State) := (s.set 10 (s.regs.get 9)).set 11 (s.regs.get 18)
def returned (r : RegMap) (s : State) : State :=
  ⟨Callee.Epilogue.result slots r (copied s).regs,s.mem⟩

structure Restorable (r : RegMap) (s : State) (d : Nat) : Prop where
  top : r.get 2 = AllocEntry.top d
  stack : s.regs.get 2 = Stack.addr d
  saved : Saved r d s.mem
  upper : Upper r s.regs

theorem leaveRun (h : Restorable r s d) :
    Early.run leavePC s (leave ++ restore) imageBank =
      some (jumpPc (r.get 1),returned r s) := by
  have result : Early.run leavePC s leave imageBank = some (restorePC,copied s) := by
    apply Instruction.link (ops := rv_ops% leave) (by kernel_rfl)
    erw [PadIntegral.move (s.regs.get 9),PadIntegral.move (s.regs.get 18)]
    rfl
  apply run_chain result
  have stack : (copied s).regs.get 2 = Stack.addr d := h.stack
  exact Callee.Epilogue.run (q := (copied s).regs) (r := r) (size := 96)
    (slots := slots) (by kernel_rfl) (by rw [stack]; exact h.saved)
    (by rw [h.top,stack,top,← Stack.plus]; rfl) rfl

theorem restored (h : Restorable r s d) : Restored r (returned r s).regs := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | exact h.upper _ (by decide)

end M0.Runtime.Kspace.Table.AllocEntry
