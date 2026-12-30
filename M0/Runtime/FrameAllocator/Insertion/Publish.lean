import M0.Runtime.FrameAllocator.Insertion.PoolSet
import M0.Runtime.Metadata.Steps

/-! The two `insert_chunk` implementations share the list splice.
p denotes the first tag store. On a fresh ID, the second tag store
reverses the branch direction but reaches the same two cases. -/
namespace M0.Runtime.FrameAllocator.Insertion.Publish
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (Read branch load move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {s : State} {p base lo : PAddr} {k : Nat} {xs : List Site}

def initOps (p : PAddr) : List Instruction := [⟨p+42,p+44,.store .sd 10 12 24⟩]

def tagPC (p : PAddr) (reuse : Bool) := if reuse then p else p+44
def goPC (p : PAddr) (reuse : Bool) := if reuse then p+2 else p+46

def goOps (p : PAddr) (reuse : Bool) : List Instruction :=
  if reuse then
    [⟨p+2,p+4,.core (.simple (.add 12 0 10))⟩,
     ⟨p+4,p+6,.core (.simple (.branch .BNE 11 0 0x2e))⟩]
  else
    [⟨p+46,p+48,.core (.simple (.add 12 0 10))⟩,
     ⟨p+48,p+50,.core (.simple (.branch .BEQ 11 0 0x1fd6))⟩]

def emptyOps (p : PAddr) : List Instruction :=
  [⟨p+6,p+8,.load .ld 12 12 8⟩,
   ⟨p+8,p+10,.core (.simple (.add 13 0 10))⟩,
   ⟨p+10,p+12,.core (.simple (.branch .BNE 12 0 0x2e))⟩,
   ⟨p+12,p+14,.store .sd 13 9 0⟩,
   ⟨p+14,p+16,.core (.simple (.branch .BEQ 11 0 0x2e))⟩,
   ⟨p+60,p+62,.store .sd 10 9 8⟩]

def moreOps (p : PAddr) : List Instruction :=
  [⟨p+52,p+54,.core (.simple (.add 13 0 10))⟩,
   ⟨p+54,p+56,.core (.simple (.branch .BEQ 12 0 0x1fd6))⟩,
   ⟨p+12,p+14,.store .sd 13 9 0⟩,
   ⟨p+14,p+16,.core (.simple (.branch .BEQ 11 0 0x2e))⟩]

theorem assign {id : PAddr} (linked : xs.map Site.instruction = initOps p)
    (legalAt : legal (bucketVA base k+24) 8 imageBank = true)
    (slot : Has s.mem (field base k 24) 8)
    (va : s.regs.get 10 = bucketVA base k) (label : s.regs.get 12 = id) :
    Early.run (p+42) s xs imageBank =
      some (p+44,⟨s.regs,put (field base k 24) 8 id s.mem⟩) := by
  apply Instruction.link linked
  unfold initOps
  erw [Segment.store (op := .sd) legalAt slot id (by exact congrArg (· + 24) va) label]
  rfl

theorem go {reuse take : Bool} {va : PAddr} (linked : xs.map Site.instruction = goOps p reuse)
    (evenA : (p+6).toNat % 2 = 0) (evenB : (p+50).toNat % 2 = 0)
    (list : s.regs.get 10 = va) (cond : bcond .BNE (s.regs.get 11) 0 = take) :
    Early.run (goPC p reuse) s xs imageBank =
      some (if take then p+50 else p+6,s.set 12 va) := by
  apply Instruction.link linked
  cases reuse
  · have inverse : bcond .BEQ (s.regs.get 11) 0 = !take := by rw [← cond]; simp [bcond,bne]
    unfold goPC goOps
    simp only [Bool.false_eq_true,ite_false]
    erw [move va (by exact list),branch (!take) evenA (by exact inverse)]
    cases take <;> rfl
  unfold goPC goOps
  simp only [ite_true]
  erw [move va (by exact list),branch take evenB (by exact cond)]
  cases take <;> rfl

def newHead (lo base : PAddr) (k : Nat) (s : State) : State :=
  ⟨(s.regs.set 12 0).set 13 (bucketVA base k),put (field base k 0) 8 (Unused.cursor lo) s.mem⟩

def newTail (lo base : PAddr) (k : Nat) (s : State) : State :=
  let t := newHead lo base k s
  ⟨t.regs,put (field base k 8) 8 (Unused.cursor lo) t.mem⟩

theorem empty (linked : xs.map Site.instruction = emptyOps p)
    (evenA : (p+56).toNat % 2 = 0) (evenB : (p+60).toNat % 2 = 0)
    (list : s.regs.get 10 = bucketVA base k) (cursor : s.regs.get 9 = Unused.cursor lo)
    (head : s.regs.get 11 = 0) (tag : s.regs.get 12 = bucketVA base k)
    (readTail : Read imageBank s.mem (bucketVA base k+8) 8 0)
    (legalHead : legal (bucketVA base k+0) 8 imageBank = true)
    (headSlot : Has s.mem (field base k 0) 8) :
    Early.run (p+6) s xs imageBank = some (p+62,newTail lo base k s) := by
  have tailSlot : Has (newHead lo base k s).mem (field base k 8) 8 :=
    (show Has s.mem (field base k 8) 8 from ⟨_,readTail.2⟩).put _ _ _
  apply Instruction.link linked
  unfold emptyOps
  erw [load (op := .ld) readTail (by exact congrArg (·+8) tag),
    move (bucketVA base k) (by exact list),branch false evenA (by rfl),
    Segment.store (op := .sd) legalHead headSlot (Unused.cursor lo) rfl (by exact cursor),
    branch true evenB (by exact congrArg (fun x => bcond .BEQ x 0) head),
    Segment.store (op := .sd) readTail.1 tailSlot (Unused.cursor lo)
      (by exact congrArg (·+8) list) (by exact cursor)]
  rfl

theorem more (linked : xs.map Site.instruction = moreOps p)
    (evenA : (p+12).toNat % 2 = 0) (evenB : (p+60).toNat % 2 = 0)
    (list : s.regs.get 10 = bucketVA base k) (cursor : s.regs.get 9 = Unused.cursor lo)
    (head : s.regs.get 11 ≠ 0) (legalHead : legal (bucketVA base k+0) 8 imageBank = true)
    (slot : Has s.mem (field base k 0) 8) :
    Early.run (p+52) (s.set 12 0) xs imageBank = some (p+16,newHead lo base k s) := by
  have ne : bcond .BEQ (s.regs.get 11) 0 = false := by simp [bcond]; exact head
  apply Instruction.link linked
  unfold moreOps
  erw [move (bucketVA base k) (by exact list),branch true evenA (by rfl),
    Segment.store (op := .sd) legalHead slot (Unused.cursor lo) rfl (by exact cursor),
    branch false evenB (by exact ne)]
  rfl

theorem jump (linked : xs.map Site.instruction = [⟨p+18,p+20,.jump 0 44⟩])
    (even : (p+62).toNat % 2 = 0) (s : State) :
    Early.run (p+18) s xs imageBank = some (p+62,s) := by
  apply Instruction.link linked
  erw [Steps.jump (p+62) (by rw [BitVec.add_assoc]; rfl) even]
  rfl

end M0.Runtime.FrameAllocator.Insertion.Publish
