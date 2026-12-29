import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Skip.Spec
import M0.Runtime.Geometry.Conditions
import M0.Runtime.PadIntegral.Steps

namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open Walk (loadPC)

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def ops : List Instruction :=
  [⟨loadPC,(rv_next% loadPC [1]),.load .ld 10 19 0⟩,
   ⟨(rv_next% loadPC [1]),(rv_next% loadPC [2]),.core (.andi 11 10 15)⟩,
   ⟨(rv_next% loadPC [2]),(rv_next% loadPC [3]),.core (.simple (.branch .BNE 11 21 0x1ff2))⟩,
   ⟨advancePC,(rv_next% advancePC [1]),.core (.simple (.addi 19 19 8))⟩,
   ⟨(rv_next% advancePC [1]),loadPC,.core (.simple (.branch .BEQ 19 20 0x4a))⟩]

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

def withEntry (a pte : PAddr) (s : State) : State :=
  ⟨s.regs,⟨a,8,nthByte (n := 8) pte⟩ :: s.mem⟩

variable {last : Bool} {bank : RamBank} {s : State} {pte : PAddr}

/-- Common suffix for ordinary reads and a load sharing the leaf
used to translate its own address. The remaining instructions do
not consume any memory resources. -/
theorem afterLoad (h : ReadyAt last bank s pte) (m : Memory) :
    execute bank (rv_next% loadPC [1]) ⟨s.regs.set 10 pte,m⟩ ops.tail =
      some ((if last then exitPC else loadPC),⟨(advance s pte).regs,m⟩) := by
  have take : bcond .BNE (pte &&& 15) (s.regs.get 21) = true := by
    rw [h.mask]
    simp only [bcond,bne_iff_ne]; exact h.skip
  have again : bcond .BEQ (s.regs.get 19 + 8) (s.regs.get 20) = last := by
    cases last
    · simp only [bcond,beq_eq_false_iff_ne]; exact h.edge
    simp only [bcond,beq_iff_eq]; exact h.edge
  simp only [ops,List.tail_cons]
  erw [PadIntegral.core 11 (pte &&& 15) (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    PadIntegral.branch (dest := advancePC) true (by decide +kernel) (by exact take) (by kernel_rfl),
    PadIntegral.core 19 (s.regs.get 19 + 8) (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    PadIntegral.branch (dest := exitPC) last (by decide +kernel) (by exact again) (by kernel_rfl)]
  rfl

theorem run (h : ReadyAt last bank s pte) :
    Early.run loadPC (withEntry (address s) pte s) sites bank =
      some ((if last then exitPC else loadPC),withEntry (address s) pte (advance s pte)) := by
  have read : Report.Word (withEntry (address s) pte s).mem (address s) 8 pte := by
    apply (head_word (s := ⟨address s,8,nthByte (n := 8) pte⟩)
      (by simp [Span.covers])).mpr
    rw [Span.read,Span.offset]
    simp only [Nat.sub_self]
    exact Geometry.Conditions.pack_eq _
  apply Instruction.link linked
  unfold withEntry ops
  erw [PadIntegral.load (op := .ld) (x := pte) ⟨h.access,read⟩
      (by change s.regs.get 19 + 0#64 = _; rw [BitVec.add_zero])]
  exact afterLoad h _

end M0.Runtime.Metadata.Borrow.Skip
