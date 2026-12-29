import M0.Runtime.Metadata.Borrow.Restore.Spec
import M0.Runtime.Metadata.Borrow.Finish.Proof
import Batteries.Tactic.OpenPrivate

namespace M0.Runtime.Metadata.Borrow.Restore
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Unlock (restoredPC)
open private M0.Runtime.Metadata.Borrow.Finish.pop from M0.Runtime.Metadata.Borrow.Finish.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def ops : List Instruction :=
  [⟨restoredPC,restoredPC+2,.core (.simple (.add 10 0 8))⟩] ++
  Finish.loads (restoredPC+2) callee ++
  [⟨restoredPC+28,restoredPC+30,.core (.simple (.addi 2 2 224))⟩,
   ⟨restoredPC+30,restoredPC+32,.core (.jalr 0 1 0)⟩]

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

theorem run {s : State} {r : RegMap} (h : Ready r s) :
    ∃ t, Early.run restoredPC s sites imageBank =
      some (jumpPc (r.get 1),t) ∧ Post r s t := by
  refine ⟨⟨result r s.regs,s.mem⟩,?_,rfl,rfl,?_,rfl,rfl,rfl⟩
  · apply Instruction.link linked
    have base : (Finish.restored r (s.regs.set 10 (s.regs.get 8)) callee).get 2 +
        BitVec.signExtend 64 (224#12) = r.get 2 := by
      change s.regs.get 2 + 224 = _
      rw [h.sp,BitVec.add_assoc]; exact BitVec.add_zero _
    rw [ops,List.append_assoc,List.singleton_append]
    erw [PadIntegral.move (s.regs.get 8),
      M0.Runtime.Metadata.Borrow.Finish.pop (r := r) (by decide +kernel) (by exact h.saved),
      PadIntegral.adjust (r.get 2) base,PadIntegral.jump (dest := jumpPc (r.get 1)) (by rfl)]
    rfl
  intro item hi
  simp only [callee,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end M0.Runtime.Metadata.Borrow.Restore
