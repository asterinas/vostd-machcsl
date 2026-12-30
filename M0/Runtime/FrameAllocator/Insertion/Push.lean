import M0.Runtime.FrameAllocator.Insertion.PoolSet
import M0.Runtime.Metadata.Steps

/-! Dispatch a push by the list ID. The compiler emits a compressed
LI for capacity 18 and a full-width LI for capacity 32, so the two
PCs on the first instruction are linked independently. -/
namespace M0.Runtime.FrameAllocator.Insertion.Push
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (Read literal branch load)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {s : State} {q p base id head : PAddr} {k capacity : Nat} {xs : List Site}

def ops (q p : PAddr) (capacity : Nat) (bad : BitVec 13) : List Instruction :=
  [⟨q,p,.core (.simple (.addi 11 0 (BitVec.ofNat 12 capacity)))⟩,
   ⟨p,p+4,.core (.simple (.branch .BGEU 10 11 bad))⟩,
   ⟨p+4,p+6,.core (.simple (.slli 10 10 5))⟩,
   ⟨p+6,p+8,.core (.simple (.add 10 10 27))⟩,
   ⟨p+8,p+10,.load .ld 12 10 24⟩,
   ⟨p+10,p+12,.load .ld 11 10 0⟩,
   ⟨p+12,p+14,.core (.simple (.branch .BEQ 12 0 0x16))⟩]

def loaded (s : State) (k : Nat) := s.set 10 (BitVec.ofNat 64 k)
def checked (s : State) (base : PAddr) (capacity k : Nat) (id head : PAddr) :=
  let u := (((loaded s k).set 11 (BitVec.ofNat 64 capacity)).set 10
    (BitVec.ofNat 64 k <<< 5)).set 10 (bucketVA base k)
  (u.set 12 id).set 11 head

theorem run {bad : BitVec 13}
    (linked : xs.map Site.instruction = ops q p capacity bad)
    (fail : (p+bad.signExtend 64).toNat % 2 = 0)
    (even : (p+34).toNat % 2 = 0)
    (lim : k < capacity) (max : capacity ≤ 32) (set : s.regs.get 27 = base)
    (readId : Read imageBank s.mem (bucketVA base k+24) 8 id)
    (readHead : Read imageBank s.mem (bucketVA base k+0) 8 head) :
    Early.run q (loaded s k) xs imageBank =
      some (if id = 0 then p+34 else p+14,checked s base capacity k id head) := by
  have small : bcond .BGEU (BitVec.ofNat 64 k) (BitVec.ofNat 64 capacity) = false := by
    simp [bcond,BitVec.ult_eq_decide]
    omega
  have addr : (BitVec.ofNat 64 k <<< 5) + s.regs.get 27 = bucketVA base k := by
    rw [set,BitVec.add_comm]; rfl
  have lit : (BitVec.ofNat 12 capacity).signExtend 64 = BitVec.ofNat 64 capacity :=
    (show ∀ i : Fin 33, (BitVec.ofNat 12 i.val).signExtend 64 = BitVec.ofNat 64 i.val
      from by decide +kernel) ⟨capacity,by omega⟩
  apply Instruction.link linked
  unfold ops
  erw [literal (BitVec.ofNat 64 capacity) lit,branch false fail (by exact small) rfl,
    Segment.shl (BitVec.ofNat 64 k <<< 5),Segment.add (bucketVA base k) (by exact addr),
    load (op := .ld) readId,load (op := .ld) readHead,
    branch (decide (id = 0)) even (by simp [bcond]; rfl)]
  simp only [decide_eq_true_eq]
  rfl

end M0.Runtime.FrameAllocator.Insertion.Push
