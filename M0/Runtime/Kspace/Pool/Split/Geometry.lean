import M0.Runtime.FrameAllocator.Lists.Stored

/-! Splitting the left half preserves the starting address. The XOR
instruction computes exactly the adjacent right half because the
selected block is aligned to twice the size of the new order. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Buddy (chunkBytes size)

def right (a : PAddr) (i : Nat) := a + size i

structure Block (b : BootConfig) (a : PAddr) (k : Nat) : Prop where
  frame : Slot.Frame b a
  aligned : a.toNat % chunkBytes k = 0
  stop : a.toNat + chunkBytes k ≤ b.limit.toNat

variable {b : BootConfig} {a : PAddr} {i j k : Nat}

theorem double (i : Nat) : chunkBytes (i+1) = chunkBytes i * 2 := by
  simp only [chunkBytes,Nat.pow_succ,Nat.mul_right_comm (2 ^ i) 2 4096]

theorem pos (i : Nat) : 0 < chunkBytes i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)

theorem grow (lt : i < j) : chunkBytes i < chunkBytes j :=
  Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) (by decide)

theorem Block.smaller (h : Block b a k) (le : i ≤ k) : Block b a i := by
  have multiple : chunkBytes i ∣ chunkBytes k :=
    Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ le) _
  have bound := Nat.le_of_dvd (pos k) multiple
  exact ⟨h.frame,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans multiple (Nat.dvd_of_mod_eq_zero h.aligned)),
    Nat.le_trans (Nat.add_le_add_left bound _) h.stop⟩

theorem Block.right_nat (h : Block b a k) (small : k < 32) (lt : i < k) :
    (right a i).toNat = a.toNat + chunkBytes i := by
  have stop := h.stop
  have less := grow lt
  rw [right,BitVec.toNat_add,Buddy.size_nat (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Block.right_ne (h : Block b a k) (small : k < 32) (lt : i < k) :
    a ≠ right a i := by
  intro eq
  have inc := h.right_nat small lt
  rw [← eq] at inc
  have := pos i
  omega

theorem Block.different (h : Block b a k) (small : k < 32) (lt : i < k) (less : j < i) :
    right a i ≠ right a j := by
  intro eq
  have high := h.right_nat small lt
  have low := h.right_nat small (Nat.lt_trans less lt)
  rw [eq] at high
  have := grow less
  omega

theorem Block.half (h : Block b a k) (small : k < 32) (lt : i < k) :
    Block b (right a i) i := by
  have bound := (h.smaller lt).stop
  rw [double] at bound
  have addr := h.right_nat small lt
  have align : (right a i).toNat % chunkBytes i = 0 := by
    rw [addr,Nat.add_mod_right,(h.smaller (Nat.le_of_lt lt)).aligned]
  have page := Nat.dvd_trans (show 4096 ∣ chunkBytes i from Nat.dvd_mul_left _ _)
    (Nat.dvd_of_mod_eq_zero align)
  have lower := h.frame.lower
  have positive := pos i
  refine ⟨⟨?_,?_,Nat.mod_eq_zero_of_dvd page⟩,align,by omega⟩
  · rw [BitVec.le_def] at lower ⊢; omega
  rw [BitVec.lt_def]; omega

theorem Block.xor (h : Block b a k) (small : k < 32) (lt : i < k) :
    size i ^^^ a = right a i := by
  have align := (h.smaller lt).aligned
  have power (n : Nat) : chunkBytes n = 2^(n+12) := by rw [Nat.pow_add]; rfl
  rw [power] at align
  have bit := Nat.testBit_mod_two_pow a.toNat (i+1+12) (i+12)
  rw [align,decide_eq_true (by omega)] at bit
  have zero : a &&& size i = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,Buddy.size_nat (by omega),power]
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases eq : i+12 = n
    · subst n; simp at bit; simp [bit]
    simp [eq]
  have general (x y : PAddr) (hz : x &&& y = 0) : y ^^^ x = x ||| y := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have bit := congrArg (fun w : PAddr => w.getLsbD j) hz
    simp only [BitVec.getLsbD_and] at bit
    simp only [BitVec.getLsbD_xor,BitVec.getLsbD_or]
    cases h₁ : x.getLsbD j <;> cases h₂ : y.getLsbD j <;>
      simp [h₁,h₂] at bit ⊢
  rw [right,BitVec.add_eq_or_of_and_eq_zero _ _ zero,general _ _ zero]

end M0.Runtime.Kspace.Pool.Split
