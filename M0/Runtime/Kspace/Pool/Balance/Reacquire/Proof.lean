import M0.Runtime.Kspace.Pool.Balance.Reacquire.Lock

/-! Publish a guard containing the global lock address and a zero
interrupt-state byte. The destination and source are selected by
the direction of the transfer, with a tail call preserving ra. -/
namespace M0.Runtime.Kspace.Pool.Balance.Reacquire
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (move core)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

def sent (s : State) (p : Inputs) (d : Bool) : State :=
  let u := checked s d
  let r := if d then
    ((((u.regs.set 13 p.pool).set 14 0).set 10 (KA.globalPool+8)).set 11 p.pool).set
      6 (PcRel.upper (rv_pc% KA.poolBalance [90]) KA.balanceToLocal)
    else ((u.regs.set 13 0).set 11 (KA.globalPool+8)).set
      6 (PcRel.upper (rv_pc% KA.poolBalance [163]) KA.balanceToGlobal)
  ⟨r,put (physical (p.cell+8)) 1 0 (put (physical p.cell) 8 KA.globalPool u.mem)⟩

variable {s : State} {p : Inputs} {d : Bool}

theorem storeRun (h : Ready s p d) :
    Early.run (storePC d) (checked s d) (store d) imageBank = some (transferPC d,sent s p d) := by
  have slot : s.regs.get 11 + 0#64 = p.cell := by rw [h.slot,BitVec.add_zero]
  have tag : s.regs.get 11 + 8 = p.cell + 8 := by rw [h.slot]
  have writable : Has s.mem (physical (p.cell+8)) 1 := ⟨_,h.tag⟩
  cases d
  · apply Instruction.link (ops := rv_ops% (store false)) (by kernel_rfl)
    unfold checked lockedState State.set
    erw [Segment.shr 0 (by kernel_rfl),
      Segment.store (op := .sd) h.guardLegal (h.guard.put _ _ _) KA.globalPool (by exact slot),
      Segment.store (op := .sb) h.tagLegal ((writable.put _ _ _).put _ _ _) 0 (by exact tag),
      Steps.addi (KA.globalPool+8),
      core 6 (PcRel.upper (rv_pc% KA.poolBalance [163]) KA.balanceToGlobal)]
    kernel_rfl
  · apply Instruction.link (ops := rv_ops% (store true)) (by kernel_rfl)
    unfold checked lockedState State.set
    erw [move p.pool (by exact h.pool),Segment.shr 0 (by kernel_rfl),
      Segment.store (op := .sd) h.guardLegal (h.guard.put _ _ _) KA.globalPool (by exact slot),
      Segment.store (op := .sb) h.tagLegal ((writable.put _ _ _).put _ _ _) 0 (by exact tag),
      Steps.addi (KA.globalPool+8),move p.pool,
      core 6 (PcRel.upper (rv_pc% KA.poolBalance [90]) KA.balanceToLocal)]
    kernel_rfl

theorem postOf (h : Ready s p d) : Post s (sent s p d) p d := by
  have writable : Has s.mem (physical (p.cell+8)) 1 := ⟨_,h.tag⟩
  refine ⟨?_,?_,other (other (same ⟨_,h.unlocked⟩ 1) h.guardLock _) h.tagLock _,?_,
    same ((writable.put _ _ _).put _ _ _) _,_,_,Writes.store ..,Writes.store ..,Writes.store ..⟩
  · unfold Dispatch Inputs.source Inputs.dest
    rw [h.lock]
    cases d
    · exact ⟨h.pool,rfl,h.order⟩
    exact ⟨rfl,rfl,h.order⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    obtain ⟨_,r6,r10,r11,_,r13,r14,r15,r16,_⟩ := hi
    cases d <;> simp only [sent,checked,lockedState,setupState,oneReg,ptrReg,statusReg,State.set,
      RegMap.get,RegMap.set,ite_eq_right r6,ite_eq_right r10,ite_eq_right r11,ite_eq_right r13,
      ite_eq_right r14,ite_eq_right r15,ite_eq_right r16,ite_true,Bool.false_eq_true,ite_false]
  rw [h.lock]
  exact other (same (h.guard.put _ _ _) KA.globalPool) h.apart 0

end M0.Runtime.Kspace.Pool.Balance.Reacquire
