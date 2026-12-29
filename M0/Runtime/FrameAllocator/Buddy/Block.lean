import M0.Runtime.FrameAllocator.Buddy.Shift
import M0.Runtime.Metadata.Borrow.Setup.Spec

/-! Each of the 32 lists uses four doublewords. The size counter
follows the lists. The allocator lock is the only word modified
between the BSS snapshot and the first insertion. -/
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL M0.Early Allocation Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def buddyVA (k : Nat) := set + (BitVec.ofNat 64 k <<< 5)
def buddyAddr (lo : PAddr) (k : Nat) := lo ^^^ size k

def Empty (m : Memory) : Prop :=
  ∀ {a n}, inside a n → apart (buddyPA+8) 4 a n → Word m a n 0

structure Vacant (m : Memory) (k : Nat) (id : PAddr) (total : PAddr := 0) : Prop where
  head : Word m (physical (buddyVA k+0)) 8 0
  tail : Word m (physical (buddyVA k+8)) 8 0
  length : Word m (physical (buddyVA k+16)) 8 0
  id : Word m (physical (buddyVA k+24)) 8 id
  total : Word m (physical (set+0x400)) 8 total

abbrev ListEmpty (m : Memory) (k : Nat) := Vacant m k 0

variable {k : Nat} {m t : Memory} {lo : PAddr}

theorem Clear.locked (h : Clear m) (edit : Writes m t (buddyPA+8) 4) : Empty t :=
  fun here away => edit.keep (h here) away

private theorem addresses : ∀ k : Fin 32, ∀ j : Fin 4,
    let v := buddyVA k.val + BitVec.ofNat 64 (j.val * 8)
    legal v 8 imageBank = true ∧ inside (physical v) 8 ∧ apart (buddyPA+8) 4 (physical v) 8 :=
  by decide +kernel

theorem legalVA (small : k < 32) (off : PAddr) (ok : off ∈ [0,8,16,24] := by decide) :
    legal (buddyVA k + off) 8 imageBank = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl
  · exact (addresses ⟨k,small⟩ 0).1
  · exact (addresses ⟨k,small⟩ 1).1
  · exact (addresses ⟨k,small⟩ 2).1
  · exact (addresses ⟨k,small⟩ 3).1

theorem Empty.list (h : Empty m) (small : k < 32) : ListEmpty m k :=
  let cell := fun j : Fin 4 =>
    let here := (addresses ⟨k,small⟩ j).2
    h here.1 here.2
  ⟨cell 0,cell 1,cell 2,cell 3,h (by decide +kernel) (by decide +kernel)⟩

theorem alignedAddr (align : lo.toNat % 4096 = 0) (small : k < 32) :
    (buddyAddr lo k).toNat % 4096 = 0 := by
  rw [buddyAddr,BitVec.toNat_xor,show 4096 = 2^12 by decide,Nat.xor_mod_two_pow,size_nat small]
  have multiple : chunkBytes k % 2^12 = 0 := Nat.mul_mod_left _ _
  rw [multiple,show lo.toNat % 2^12 = 0 from align]
  rfl

theorem fromCursor (align : lo.toNat % 4096 = 0) (k : Nat) :
    (((((lo >>> 6) + Setup.metaBase) >>> 6) <<< 12) + ((1 : PAddr) <<< 51)) ^^^ size k = buddyAddr lo k := by
  unfold buddyAddr
  apply congrArg (· ^^^ size k)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show Setup.metaBase.toNat = 2^64 - 2^45 by decide,show ((1 : PAddr) <<< 51).toNat = 2^51 by decide]
  omega

end M0.Runtime.FrameAllocator.Buddy
