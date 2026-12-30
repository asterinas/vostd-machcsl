import M0.Runtime.Kspace.Pool.Balance.Count
import M0.Runtime.Kspace.Pool.Balance.Head

/-! The requested amount can be less than a page. In this case the
executable subtracts 64 from 63 and masks the result to 32 bits. -/
namespace M0.Runtime.Kspace.Pool.Balance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (branch literal load move core)

set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

variable {s : State} {p : Inputs} {d : Bool}

def prepared (s : State) (p : Inputs) (d : Bool) :=
  let u := sized s p d
  let v := if d then (u.set 14 (p.delta d)).set 12 (-1) else (u.set 12 (p.delta d)).set 15 (-1)
  (v.set 14 (p.pages d)).set 12 0xffffffff

theorem prepareRun (s : State) (p : Inputs) (d : Bool) :
    Early.run (beginPC d) (sized s p d) (beginMove d) imageBank =
      some (if p.pages d = 0 then zeroPC d else countPC d,prepared s p d) := by
  have eq : bcond .BEQ (p.pages d) 0 = decide (p.pages d = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bcond,beq_iff_eq,decide_eq_true_eq]
  have mask : (-1#64) >>> 32 = 0xffffffff#64 := by decide +kernel
  cases d
  · apply Instruction.link (ops := rv_ops% (beginMove false)) (by kernel_rfl)
    erw [Steps.sub (p.delta false),literal (-1),Segment.shr (p.pages false),
      Segment.shr 0xffffffff (by exact mask),
      branch (dest := zeroPC false) _ (by decide +kernel) (by exact eq) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  · apply Instruction.link (ops := rv_ops% (beginMove true)) (by kernel_rfl)
    erw [Steps.sub (p.delta true),literal (-1),Segment.shr (p.pages true),
      Segment.shr 0xffffffff (by exact mask),
      branch (dest := zeroPC true) _ (by decide +kernel) (by exact eq) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl

theorem preparedArgs (h : Ready s p) (d : Bool) : Args (prepared s p d) p d := by
  cases d <;> exact ⟨h.pool,h.slot,rfl,h.heldLock,rfl⟩

private def zeroResult (s : State) :=
  ((((s.set 14 64).set 15 63).set 15 (-1)).set 14 2).set 12 0xffffffff

theorem zeroAt {held : Bool} (h : OrderArgs s p d held) (zeroPages : p.pages d = 0) :
    ∃ t, Early.run (zeroPC d) s (zero d) imageBank = some (afterCount d held,t) ∧
      t.mem = s.mem ∧ Value t p d := by
  have neq : bcond .BEQ (s.regs.get 13) 2 = !held := by
    rw [← h.flag]
    simp [bcond,bne]
  have trim : s.regs.get 12 &&& (-1) = 0xffffffff := by rw [h.mask]; decide +kernel
  refine ⟨zeroResult s,?_,rfl,h.pool,h.slot,?_⟩
  · cases d
    · apply Instruction.link (ops := rv_ops% (zero false)) (by kernel_rfl)
      erw [literal 64,literal 63,Steps.sub (-1),literal 2,Segment.mask 0xffffffff (by exact trim),
        branch (dest := rv_pc% KA.poolBalance [144]) (!held) (by decide +kernel)
          (by exact neq) (by kernel_rfl)]
      cases held <;> kernel_rfl
    · apply Instruction.link (ops := rv_ops% (zero true)) (by kernel_rfl)
      erw [literal 64,literal 63,Steps.sub (-1),literal 2,Segment.mask 0xffffffff (by exact trim),
        branch (dest := rv_pc% KA.poolBalance [69]) (!held) (by decide +kernel)
          (by exact neq) (by kernel_rfl)]
      cases held <;> kernel_rfl
  · rw [Inputs.order,ite_eq_left zeroPages]
    rfl

theorem zeroRun (h : Args s p d) (zeroPages : p.pages d = 0) :
    ∃ t, Early.run (zeroPC d) s (zero d) imageBank = some (callPC d,t) ∧
      t.mem = s.mem ∧ Value t p d :=
  zeroAt h.held zeroPages

def entered (s : State) (p : Inputs) (d : Bool) :=
  if d then
    let u := (((s.set 13 p.pool).set 15 p.lock).set 10 (p.lock+8)).set 11 p.pool
    u.set 6 (PcRel.upper (rv_pc% KA.poolBalance [186]) KA.balanceToLocal)
  else
    ((s.set 14 p.lock).set 11 (p.lock+8)).set 6
      (PcRel.upper (rv_pc% KA.poolBalance [174]) KA.balanceToGlobal)

theorem callRun (h : Value s p d) (word : PadIntegral.Read imageBank s.mem p.cell 8 p.lock) :
    Early.run (callPC d) s (call d) imageBank = some (transferPC d,entered s p d) := by
  have slot : s.regs.get 11 + 0#64 = p.cell := by rw [h.slot,BitVec.add_zero]
  cases d
  · apply Instruction.link (ops := rv_ops% (call false)) (by kernel_rfl)
    erw [load (op := .ld) (x := p.lock) word (by exact slot),Steps.addi (p.lock+8),
      core 6 (PcRel.upper (rv_pc% KA.poolBalance [174]) KA.balanceToGlobal)]
    kernel_rfl
  · apply Instruction.link (ops := rv_ops% (call true)) (by kernel_rfl)
    erw [move p.pool (by exact h.pool),load (op := .ld) (x := p.lock) word (by exact slot),
      Steps.addi (p.lock+8),move p.pool,core 6 (PcRel.upper (rv_pc% KA.poolBalance [186]) KA.balanceToLocal)]
    kernel_rfl

end M0.Runtime.Kspace.Pool.Balance
