import M0.Runtime.Metadata.Borrow.Follow.Decode
import M0.Runtime.Metadata.Borrow.Segment.Byte

/-! The two intermediate loads inspect the valid bit of a doubleword.
At the last level a byte load and the inverse test select leaf creation
or the collision branch. All three lookups preserve the original PTE. -/
namespace M0.Runtime.Metadata.Borrow.Follow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reserve (Level)
open Descend (offset cursor address destReg shift)
open M0.Bare
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def childOps (p : PAddr) (k : BitVec 6) (target : BitVec 13) : List Instruction :=
  [⟨p,p+4,.core (.simple (.srli 10 18 k))⟩,
   ⟨p+4,p+8,.core (.simple (.and 26 10 27))⟩,
   ⟨p+8,p+10,.core (.simple (.add 26 26 8))⟩,
   ⟨p+10,p+14,.load .ld 10 26 0⟩,
   ⟨p+14,p+18,.core (.andi 11 10 1)⟩,
   ⟨p+18,p+22,.core (.simple (.branch .BNE 11 0 target))⟩]

def tail (l : Level) : List Instruction :=
  let p := afterGuard l + 8
  match l with
  | .root => childOps p 27 0x1efc
  | .middle => childOps p 18 0x1fa
  | .last =>
    [⟨p,p+4,.core (.simple (.srli 10 18 9))⟩,
     ⟨p+4,p+8,.core (.simple (.and 10 10 27))⟩,
     ⟨p+8,p+10,.core (.simple (.add 8 8 10))⟩,
     ⟨p+10,p+14,.load .lbu 10 8 0⟩,
     ⟨p+14,p+16,.core (.andi 10 10 1)⟩,
     ⟨p+16,p+20,.core (.simple (.branch .BEQ 10 0 0x1c66))⟩]

theorem decoded (l : Level) : (sites l).map Site.instruction = unpackOps l ++ tail l := by
  cases l <;> kernel_rfl

variable {s : State} {bank : RamBank} {a : PAddr} {l : Level}

private theorem executeAll (h : Ready bank s a l) (pte : PAddr) :
    let pa := address a (s.regs.get 18) l
    execute bank (entry l) (Skip.withEntry pa pte s) (unpackOps l ++ tail l) =
      some (dest l pte,Skip.withEntry pa pte ⟨result s.regs a l pte,s.mem⟩) := by
  let va := s.regs.get 18
  have same : ((va >>> shift l) &&& s.regs.get 27) = offset va l := by rw [h.indexMask]; rfl
  have addr : offset va l + direct a = cursor a va l := BitVec.add_comm _ _
  have read := Segment.Cell.here s pte h.access h.addr
  have low := Segment.Cell.byte s pte h.access h.addr
  dsimp only
  rw [decode h]
  cases l with
  | root | middle =>
    simp only [tail,childOps]
    erw [Segment.shr (va >>> _),Segment.mask _ (by exact same),Segment.add _ (by exact addr),
      Segment.deref read,PadIntegral.core 11 (pte &&& 1)
        (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
      PadIntegral.branch (pte &&& 1 != 0) (by decide +kernel) (by rfl) rfl]
    rfl
  | last =>
    have destEq : dest .last pte =
        (if pte &&& 1 == 0 then Descend.exitPC .last else present .last) := by simp [dest,bne]
    simp only [tail]
    erw [Segment.shr (va >>> 9),Segment.mask _ (by exact same),
      Segment.add (cursor a va .last),PadIntegral.load (op := .lbu)
        (x := nthByte (n := 8) pte 0) low (by exact BitVec.add_zero _),
      PadIntegral.core 10 (pte &&& 1) (by
        simp only [Action.compute,checkedWrite,applyWord_eq]
        rw [← Segment.Cell.validBit pte]; rfl),RegMap.set_set_same,
      PadIntegral.branch (dest := Descend.exitPC .last) (pte &&& 1 == 0)
        (by decide +kernel) (by rfl) (by kernel_rfl)]
    rw [destEq]
    rfl

private theorem post (s : State) (a : PAddr) (l : Level) (pte : PAddr) :
    Post s ⟨result s.regs a l pte,s.mem⟩ a l pte := by
  refine ⟨rfl,rfl,by cases l <;> rfl,by cases l <;> rfl,?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    cases l <;> simp only [result,unpack,RegMap.get,RegMap.set,ite_eq_right hi.1,
      ite_eq_right hi.2.1,ite_eq_right hi.2.2.1,ite_eq_right hi.2.2.2]
  intro ne
  cases l <;> first | contradiction | rfl

theorem run (h : Ready bank s a l) (pte : PAddr) :
    let pa := address a (s.regs.get 18) l
    ∃ t, Early.run (entry l) (Skip.withEntry pa pte s) (sites l) bank =
      some (dest l pte,Skip.withEntry pa pte t) ∧ Post s t a l pte :=
  ⟨_,Instruction.link (decoded l) (executeAll h pte),post s a l pte⟩

end M0.Runtime.Metadata.Borrow.Follow
