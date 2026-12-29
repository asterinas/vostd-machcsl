import M0.Runtime.Metadata.Mark.Select.Inputs
import M0.Runtime.Metadata.Steps
import M0.Code.Project

/-! At the end of the table the fast path accepts the last usable
entry. The ordinary path stops as soon as a record ends at or below
the tracked minimum. -/
namespace M0.Runtime.Metadata.Mark.Select
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare M0.Regions.Normalize Allocation Borrow
open PadIntegral (literal core branch move)

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

private def tagOps := rv_ops% test
private def initOps := rv_ops% initial
private def fieldsOps := rv_ops% fields
private def loadOps := rv_ops% load

variable {s : State} {first : Bool} {x : Region} {j : Nat} {a : PAddr}

theorem beginRow (h : Ready j a x first s) :
    Early.run Start.loopPC s test imageBank =
      some (if first then firstPC else testPC,s) := by
  have same : s.regs.get 10 &&& 1 = flag first := by rw [h.flag]; cases first <;> rfl
  have cond : bcond .BEQ (s.regs.get 10) (s.regs.get 0) = first := by
    rw [h.flag]; cases first <;> rfl
  apply Instruction.link (ops := tagOps) (by kernel_rfl)
  unfold tagOps
  erw [core 10 (flag first) (by
        simp only [Action.compute,applyWord_eq]
        erw [same]
        rfl),
    set_known _ 10 _ h.flag,branch (dest := firstPC) first (by decide +kernel) cond (by kernel_rfl)]
  rfl

def peeked (r : RegMap) (j : Nat) := (r.set 10 (cursor (j+1))).set 11 8

theorem peek (h : Ready j a x true s) :
    Early.run firstPC s initial imageBank = some (fieldsPC,⟨peeked s.regs j,s.mem⟩) := by
  have tag := h.record.tag
  rw [(h.firstRow rfl).1] at tag
  apply Instruction.link (ops := initOps) (by kernel_rfl)
  unfold initOps
  erw [move (cursor (j+1)) (by exact h.endp),
    PadIntegral.load (op := .lbu) (x := 8) tag (by exact last j),
    branch (dest := fieldsPC) true (by decide +kernel) (by
      change bcond .BLTU (s.regs.get 19) 8 = true
      rw [h.limit]; rfl) (by kernel_rfl)]
  rfl

def prefixRegs (r : RegMap) (j : Nat) (first : Bool) :=
  if first then (peeked r j).set 13 (cursor j)
  else (r.set 13 (cursor j)).set 10 (cursor (j+1))

def values (r : RegMap) (j : Nat) (a : PAddr) (x : Region) (first : Bool) :=
  let v := ((prefixRegs r j first).set 11 x.start).set 12 x.size
  (v.set 14 a).set 12 (stop x)

theorem initialFields (h : Ready j a x true s) :
    Early.run fieldsPC ⟨peeked s.regs j,s.mem⟩ fields imageBank =
      some (dispatchPC,⟨values s.regs j a x true,s.mem⟩) := by
  have cond : bcond .BLTU a (stop x) = true := by
    exact decide_eq_true (h.firstRow rfl).2
  apply Instruction.link (ops := fieldsOps) (by kernel_rfl)
  unfold fieldsOps
  erw [Steps.addi (cursor j) (by exact back j),
    PadIntegral.load (op := .ld) (x := x.start) h.record.start (by exact back j),
    PadIntegral.load (op := .ld) (x := x.size) h.record.size (by exact before j),
    PadIntegral.load (op := .ld) (x := a) h.lower (by
      change s.regs.get 9 + (-0x134) = _; rw [h.info,BitVec.sub_eq_add_neg]),
    Segment.add (stop x) (by exact BitVec.add_comm x.size x.start),
    branch (dest := dispatchPC) true (by decide +kernel) (by exact cond) (by kernel_rfl)]
  rfl

theorem regular (h : Ready j a x false s) :
    Early.run testPC s load imageBank =
      some (if a < stop x then dispatchPC else Start.exitPC,⟨values s.regs j a x false,s.mem⟩) := by
  have cond : bcond .BGEU a (stop x) = !(decide (a < stop x)) := rfl
  apply Instruction.link (ops := loadOps) (by kernel_rfl)
  unfold loadOps
  erw [Steps.addi (cursor j) (by
      change s.regs.get 21 + (-24) = _; rw [h.endp,back]),
    move (cursor (j+1)) (by exact h.endp),
    PadIntegral.load (op := .ld) (x := x.start) h.record.start (by
      change s.regs.get 21 + (-24) = _; rw [h.endp,back]),
    PadIntegral.load (op := .ld) (x := x.size) h.record.size (by
      change s.regs.get 21 + (-16) = _; rw [h.endp,before]),
    PadIntegral.load (op := .ld) (x := a) h.lower (by
      change s.regs.get 9 + (-0x134) = _; rw [h.info,BitVec.sub_eq_add_neg]),
    Segment.add (stop x) (by exact BitVec.add_comm x.size x.start),
    branch (dest := Start.exitPC) _ (by decide +kernel) cond (by kernel_rfl)]
  by_cases active : a < stop x
  · rw [ite_eq_left active,decide_eq_true active]; rfl
  rw [ite_eq_right active,decide_eq_false active]; rfl

end M0.Runtime.Metadata.Mark.Select
