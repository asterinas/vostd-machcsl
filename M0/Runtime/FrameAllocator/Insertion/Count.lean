import M0.Runtime.FrameAllocator.Insertion.PoolSet
import M0.Runtime.Metadata.Steps

/-! Increment an arbitrary bucket length and the enclosing buddy
set's aggregate byte count. Both additions use RV64 arithmetic. -/
namespace M0.Runtime.FrameAllocator.Insertion.Count
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (Read load)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {t : State} {p base total len : PAddr} {k capacity : Nat} {xs : List Site}

def ops (p : PAddr) (capacity : Nat) : List Instruction :=
  [⟨p,p+2,.load .ld 11 10 16⟩,
   ⟨p+2,p+6,.load .ld 12 27 (BitVec.ofNat 12 (32*capacity))⟩,
   ⟨p+6,p+8,.core (.simple (.addi 11 11 1))⟩,
   ⟨p+8,p+10,.core (.simple (.add 12 12 19))⟩,
   ⟨p+10,p+12,.store .sd 10 11 16⟩,
   ⟨p+12,p+16,.store .sd 27 12 (BitVec.ofNat 12 (32*capacity))⟩]

def incLength (base : PAddr) (k : Nat) (m : Memory) (len : PAddr) :=
  put (field base k 16) 8 (len+1) m
def incTotal (base : PAddr) (capacity k : Nat) (total : PAddr) (m : Memory) (len : PAddr) :=
  put (totalPA base capacity) 8 (total+Buddy.size k) (incLength base k m len)

def counted (base : PAddr) (capacity k : Nat) (len total : PAddr) (u : State) : State :=
  ⟨(((u.regs.set 11 len).set 12 total).set 11 (len+1)).set 12 (total+Buddy.size k),
    incTotal base capacity k total u.mem len⟩

theorem run (linked : xs.map Site.instruction = ops p capacity)
    (max : capacity ≤ 32)
    (atList : t.regs.get 10 = bucketVA base k)
    (atSet : t.regs.get 27 = base) (atSize : t.regs.get 19 = Buddy.size k)
    (readLen : Read imageBank t.mem (bucketVA base k+16) 8 len)
    (readTotal : Read imageBank t.mem (totalVA base capacity) 8 total) :
    Early.run p t xs imageBank = some (p+16,counted base capacity k len total t) := by
  have list := congrArg (· + 16) atList
  have offset : (BitVec.ofNat 12 (32*capacity)).signExtend 64 = BitVec.ofNat 64 (32*capacity) :=
    (show ∀ i : Fin 33, (BitVec.ofNat 12 (32 * i.val)).signExtend 64 = BitVec.ofNat 64 (32 * i.val)
      from by decide +kernel) ⟨capacity,by omega⟩
  have set : t.regs.get 27 + (BitVec.ofNat 12 (32*capacity)).signExtend 64 =
      totalVA base capacity := by rw [atSet,offset]; rfl
  have totalSlot : Has (incLength base k t.mem len) (totalPA base capacity) 8 :=
    (show Has t.mem (totalPA base capacity) 8 from ⟨_,readTotal.2⟩).put _ _ _
  have add : total + t.regs.get 19 = total + Buddy.size k := by rw [atSize]
  apply Instruction.link linked
  unfold ops
  erw [load (op := .ld) readLen (by exact list),load (op := .ld) readTotal (by exact set),
    Steps.addi (len+1),Segment.add (total + Buddy.size k) (by exact add),
    Segment.store (op := .sd) readLen.1 ⟨_,readLen.2⟩ (len+1) (by exact list),
    Segment.store (op := .sd) readTotal.1 totalSlot (total+Buddy.size k) (by exact set)]
  rfl

end M0.Runtime.FrameAllocator.Insertion.Count
