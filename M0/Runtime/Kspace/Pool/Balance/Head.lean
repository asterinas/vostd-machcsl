import M0.Code.Project
import M0.Runtime.Kspace.Pool.Balance.Spec
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! Read the two pool sizes and the CPU count. The guard flag is not
assumed to be zero, and the CPU count can be any nonzero 32-bit value. -/
namespace M0.Runtime.Kspace.Pool.Balance
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (load literal branch core)

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

def loaded (s : State) (p : Inputs) :=
  let u := (((s.set 13 (p.flag.setWidth 64)).set 12 2).set 12 p.lock).set 12 p.total
  (u.set 14 (PcRel.upper (rv_pc% KA.poolBalance [8]) KA.numCpus)).set 14 (p.cpus.setWidth 64)

def divided (s : State) (p : Inputs) := (loaded s p).set 15 p.share
def tested (s : State) (p : Inputs) :=
  (((divided s p).set 12 p.held).set 16 p.upper).set 14 p.half
def sized (s : State) (p : Inputs) (inward : Bool) :=
  if inward then (tested s p).set 15 p.lower else tested s p

variable {s : State} {p : Inputs}

theorem loadRun (h : Ready s p) :
    Early.run entry s start imageBank = some (divPC,loaded s p) := by
  have address : PcRel.upper (rv_pc% KA.poolBalance [8]) KA.numCpus +
      (PcRel.lo12 (rv_pc% KA.poolBalance [8]) KA.numCpus).signExtend 64 = KA.numCpus :=
    by decide +kernel
  have held : bcond .BNE (p.flag.setWidth 64) 2 = true := by simp [bcond]; exact h.heldLock
  have cpu : bcond .BEQ (p.cpus.setWidth 64) 0 = false := by simp [bcond]; exact h.positive
  apply Instruction.link (ops := rv_ops% start) (by kernel_rfl)
  erw [load (op := .lbu) (x := p.flag) h.tag (by change s.regs.get 11 + 8 = p.cell + 8; rw [h.slot]),literal 2,
    branch (dest := guardPC) true (by decide +kernel) (by exact held) (by kernel_rfl),
    load (op := .ld) (x := p.lock) h.guard (by
      change s.regs.get 11 + 0#64 = p.cell
      rw [h.slot,BitVec.add_zero]),
    load (op := .ld) (x := p.total) h.amount,
    core 14 (PcRel.upper (rv_pc% KA.poolBalance [8]) KA.numCpus),
    load (op := .lwu) (x := p.cpus) h.count (by exact address),
    branch (dest := rv_pc% KA.poolBalance [188]) false (by decide +kernel)
      (by exact cpu) (by kernel_rfl)]
  rfl

private theorem ge (x y : PAddr) : bcond .BGEU x y = decide (y ≤ x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bcond,BitVec.ult_eq_decide,← decide_not,decide_eq_true_eq,Nat.not_lt,BitVec.le_def]

theorem testAt (pool : s.regs.get 10 = p.pool)
    (available : PadIntegral.Read imageBank s.mem (p.pool + 0x240) 8 p.held) :
    Early.run testPC (divided s p) test imageBank =
      some (if p.upper ≤ p.held then highPC else lowPC,tested s p) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [load (op := .ld) (x := p.held) available (by
      change s.regs.get 10 + 0x240 = p.pool + 0x240
      rw [pool]),
    core 16 p.upper (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),Segment.shr p.half,
    branch (dest := highPC) _ (by decide +kernel) (by exact ge p.held p.upper) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem testRun (h : Ready s p) :
    Early.run testPC (divided s p) test imageBank =
      some (if p.upper ≤ p.held then highPC else lowPC,tested s p) :=
  testAt h.pool h.available

theorem lowRun (s : State) (p : Inputs) :
    Early.run lowPC (tested s p) low imageBank =
      some (if p.lower ≤ p.held then retPC else beginPC true,sized s p true) := by
  apply Instruction.link (ops := rv_ops% low) (by kernel_rfl)
  erw [Segment.shr p.lower,
    branch (dest := retPC) _ (by decide +kernel) (by exact ge p.held p.lower) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem highRun (s : State) (p : Inputs) :
    Early.run highPC (tested s p) high imageBank =
      some (if p.held = 0 then retPC else beginPC false,sized s p false) := by
  have eq : bcond .BEQ p.held 0 = decide (p.held = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bcond,beq_iff_eq,decide_eq_true_eq]
  apply Instruction.link (ops := rv_ops% high) (by kernel_rfl)
  erw [branch (dest := retPC) _ (by decide +kernel) (by exact eq) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem retRun (s : State) :
    Early.run retPC s ret imageBank = some (jumpPc (s.regs.get 1),s) := by
  apply Instruction.link (ops := rv_ops% ret) (by kernel_rfl)
  exact PadIntegral.jump rfl

end M0.Runtime.Kspace.Pool.Balance
