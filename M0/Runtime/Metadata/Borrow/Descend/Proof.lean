import M0.Runtime.Metadata.Borrow.Descend.Spec
import M0.Runtime.Metadata.Borrow.Segment.Byte
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! The mask, shift and validity test are taken from the three decoded
blocks. A read of the low byte leaves the whole doubleword available
for the subsequent leaf write. -/
namespace M0.Runtime.Metadata.Borrow.Descend
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open M0.Early.Instruction (execute)
open Reserve (Level)

set_option maxHeartbeats 1400000
set_option maxRecDepth 32768

def childOps (p : PAddr) (k : BitVec 6) (branch : BitVec 13) : List Instruction :=
  [⟨p,p+2,.load .ld 27 2 80⟩,
   ⟨p+2,p+6,.core (.simple (.srli 10 18 k))⟩,
   ⟨p+6,p+10,.core (.simple (.and 26 10 27))⟩,
   ⟨p+10,p+12,.core (.simple (.add 26 26 8))⟩,
   ⟨p+12,p+16,.load .ld 10 26 0⟩,
   ⟨p+16,p+20,.core (.andi 11 10 1)⟩,
   ⟨p+20,p+24,.core (.simple (.branch .BEQ 11 0 branch))⟩]

def ops : Level → List Instruction
  | .root => childOps (Install.exitPC .root) 27 0x10c
  | .middle => childOps (Install.exitPC .middle) 18 0x1e0e
  | .last =>
    let p := Install.exitPC .last
    [⟨p,p+2,.load .ld 27 2 80⟩,
     ⟨p+2,p+6,.core (.simple (.srli 10 18 9))⟩,
     ⟨p+6,p+10,.core (.simple (.and 10 10 27))⟩,
     ⟨p+10,p+12,.core (.simple (.add 8 8 10))⟩,
     ⟨p+12,p+16,.load .lbu 10 8 0⟩,
     ⟨p+16,p+18,.core (.andi 10 10 1)⟩,
     ⟨p+18,p+22,.core (.simple (.branch .BNE 10 0 0x3a2))⟩]

theorem decoded (l : Level) : (sites l).map Site.instruction = ops l := by
  cases l <;> kernel_rfl

variable {bank : RamBank} {s : State} {a : PAddr} {l : Level}

private theorem executeAll (h : Ready bank s a l) :
    let pa := address a (s.regs.get 18) l
    execute bank (Install.exitPC l) (Skip.withEntry pa 0 s) (ops l) =
      some (exitPC l,Skip.withEntry pa 0 ⟨result s.regs a l,s.mem⟩) := by
  have stack := Segment.Cell.far (pte := 0) h.mask h.away
  let va := s.regs.get 18
  have addr : offset va l + s.regs.get 8 = cursor a va l := by
    rw [h.base,BitVec.add_comm]
    rfl
  have same : ((va >>> shift l) &&& Setup.indexMask) = offset va l := rfl
  have read := Segment.Cell.here s 0 h.access h.addr
  have low := Segment.Cell.byte s 0 h.access h.addr
  dsimp only
  cases l with
  | last =>
    simp only [ops]
    erw [PadIntegral.load (op := .ld) (x := Setup.indexMask) stack,
      Segment.shr (va >>> 9),Segment.mask (offset va .last),
      Segment.add (cursor a va .last) (by rw [← addr]; exact BitVec.add_comm _ _),
      PadIntegral.load (op := .lbu) (x := 0) low (by exact BitVec.add_zero _)]
    rfl
  | root | middle =>
    simp only [ops,childOps]
    erw [PadIntegral.load (op := .ld) (x := Setup.indexMask) stack,
      Segment.shr (va >>> _),Segment.mask _ (by exact same),
      Segment.add _ (by exact addr),Segment.deref read]
    rfl

private theorem post (s : State) (a : PAddr) (l : Level) :
    Post s ⟨result s.regs a l,s.mem⟩ a l := by
  refine ⟨rfl,rfl,by cases l <;> rfl,by cases l <;> rfl,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  cases l <;> simp only [result,RegMap.get,RegMap.set,ite_eq_right hi.1,
    ite_eq_right hi.2.1,ite_eq_right hi.2.2.1,ite_eq_right hi.2.2.2.1,ite_eq_right hi.2.2.2.2]

theorem run (h : Ready bank s a l) :
    let pa := address a (s.regs.get 18) l
    ∃ t, Early.run (Install.exitPC l) (Skip.withEntry pa 0 s) (sites l) bank =
      some (exitPC l,Skip.withEntry pa 0 t) ∧ Post s t a l :=
  ⟨_,Instruction.link (decoded l) (executeAll h),post s a l⟩

end M0.Runtime.Metadata.Borrow.Descend
