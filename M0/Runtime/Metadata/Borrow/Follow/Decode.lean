import M0.Runtime.Metadata.Borrow.Follow.Spec
import M0.Runtime.Metadata.Borrow.Segment.Steps
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! Check for a conflicting leaf, then extract and map the child
address. The last guard uses a compressed branch to the same target. -/
namespace M0.Runtime.Metadata.Borrow.Follow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reserve (Level)
open Descend (offset cursor address destReg shift)
open M0.Bare
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1050000

def afterGuard (l : Level) := entry l + if l == .last then 6 else 8
def conflict := entry .last + 0xea

def reject : Level → BitVec 13
  | .root => 0x220
  | .middle => 0x302
  | .last => 0xe6

def unpackOps (l : Level) : List Instruction :=
  let p := entry l
  let q := afterGuard l
  [⟨p,p+4,.core (.andi 11 10 14)⟩,
   ⟨p+4,q,.core (.simple (.branch .BNE 11 0 (reject l)))⟩,
   ⟨q,q+2,.core (.simple (.slli 10 10 2))⟩,
   ⟨q+2,q+4,.load .ld 8 2 88⟩,
   ⟨q+4,q+6,.core (.simple (.and 8 8 10))⟩,
   ⟨q+6,q+8,.core (.simple (.add 8 8 23))⟩]

variable {bank : RamBank} {s : State} {a : PAddr} {l : Level}

theorem decode (h : Ready bank s a l) (pte : PAddr) (rest : List Instruction) :
    let pa := address a (s.regs.get 18) l
    execute bank (entry l) (Skip.withEntry pa pte s) (unpackOps l ++ rest) =
      execute bank (afterGuard l + 8) (Skip.withEntry pa pte ⟨unpack s.regs a,s.mem⟩) rest := by
  have stack := Segment.Cell.far (pte := pte) h.mask h.away
  have target : a + s.regs.get 23 = direct a := by
    rw [h.linear,BitVec.add_comm]; rfl
  simp only [unpackOps,List.cons_append,List.nil_append]
  erw [PadIntegral.core 11 0 (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      rw [← h.pointer]; rfl),
    PadIntegral.branch (dest := conflict) false (by decide +kernel) (by rfl)
      (by cases l <;> decide +kernel),
    Segment.shl (s.regs.get 10 <<< 2),PadIntegral.load (op := .ld) (x := Setup.ppnMask) stack,
    Segment.mask a (by exact h.decoded),RegMap.set_set_same,
    Segment.add (direct a) (by exact target),RegMap.set_set_same]
  rfl

end M0.Runtime.Metadata.Borrow.Follow
