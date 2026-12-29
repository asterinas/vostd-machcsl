import M0.Runtime.FrameAllocator.Buddy.Order
import M0.Runtime.Metadata.DescriptorComplete

/-! The splitter takes the largest power-of-two chunk fitting both the
remaining byte count and the address alignment. A nonzero range
starting below the end of descriptor coverage cannot fit a block
of order 32. A range starting at zero instead lies below the kernel. -/
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL Allocation Metadata FrameMeta

set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

structure Range (lo bytes : PAddr) : Prop where
  aligned : lo.toNat % 4096 = 0
  multiple : bytes.toNat % 4096 = 0
  positive : 4096 ≤ bytes.toNat
  bound : lo.toNat + bytes.toNat < 2^45
  small : lo = 0 → bytes.toNat < 2^44

/-- A 64-byte descriptor describes 4096 bytes of RAM. The address
limit for the descriptors therefore bounds the tracked RAM itself. -/
theorem limit {b : BootConfig} (p : Plan b) (cov : Descriptor.covered b) :
    b.ram.limit < 2^45 := by
  have low := (trackedBounds b.ram).1
  have bot := p.bottom
  rw [p.table_eq] at bot
  have above := Descriptor.above p
  have exactEnd := (countBounds p.valid).2.1
  unfold Descriptor.covered linearLimit at cov
  omega

def bias : PAddr := 0xfffffff4

def addressOrder (lo : PAddr) := (bias + 11) &&& (lo.ctz + bias)

def pick (lo bytes : PAddr) :=
  if (addressOrder lo).ult (sizeOrder bytes) then addressOrder lo else sizeOrder bytes

def order (lo bytes : PAddr) := min (lo.ctz.toNat-12) (bytes.toNat / 4096).log2

def chunkBytes (k : Nat) := 2^k * 4096

variable {lo bytes : PAddr} {i : Nat}

theorem aligned_iff (a : PAddr) (hi : i ≤ 64) :
    a.toNat % 2 ^ i = 0 ↔ i ≤ a.ctz.toNat := by
  constructor
  · intro zero
    by_cases nonzero : a = 0
    · subst a
      rw [BitVec.toNat_ctz,ite_eq_left rfl]
      exact hi
    by_cases large : i ≤ a.ctz.toNat
    · exact large
    have bit := Nat.testBit_mod_two_pow a.toNat i a.ctz.toNat
    rw [zero,BitVec.testBit_toNat,BitVec.getLsbD_true_ctz_of_ne_zero nonzero,
      decide_eq_true (Nat.lt_of_not_ge large)] at bit
    simp at bit
  intro lower
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,BitVec.testBit_toNat]
  by_cases before : j < i
  · simp [BitVec.getLsbD_false_of_lt_ctz (Nat.lt_of_lt_of_le before lower)]
  · simp [before]

theorem trailingBound (a : PAddr) : a.ctz.toNat ≤ 64 := by
  by_cases h : a = 0
  · subst a; decide +kernel
  exact Nat.le_of_lt (show a.ctz.toNat < 64 from BitVec.ctz_lt_iff_ne_zero.mpr h)

theorem addressOrder_eq (aligned : lo.toNat % 4096 = 0) :
    (addressOrder lo).toNat = lo.ctz.toNat-12 := by
  have loBit := (aligned_iff lo (i := 12) (by decide)).mp aligned
  have top := trailingBound lo
  have biasVal : bias.toNat = 2^32-12 := by decide +kernel
  rw [addressOrder,BitVec.and_comm,BitVec.toNat_and,BitVec.toNat_add_of_lt (by omega),
    show (bias+11).toNat = 2^32-1 by decide +kernel,
    Nat.and_two_pow_sub_one_eq_mod,biasVal]
  omega

namespace Range
variable (h : Range lo bytes)
include h

theorem maxOrder : (bytes.toNat/4096).log2 ≤ 32 := by
  have total := h.bound
  have enough := h.positive
  have small : (bytes.toNat/4096).log2 < 33 := (Nat.log2_lt (by omega)).mpr (by omega)
  omega

theorem pick_eq : (pick lo bytes).toNat = order lo bytes := by
  have mask := addressOrder_eq h.aligned
  have size : (sizeOrder bytes).toNat = (bytes.toNat/4096).log2 := by
    have hi := h.maxOrder
    rw [sizeOrder_eq h.positive,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold pick order
  simp only [BitVec.ult_eq_decide,decide_eq_true_eq]
  split <;> omega

theorem capacity : order lo bytes < 32 := by
  by_cases small : order lo bytes < 32
  · exact small
  have bits : 44 ≤ lo.ctz.toNat := by unfold order at small; omega
  have left := (aligned_iff lo (i := 44) (by decide)).mpr bits
  have hi : 32 ≤ (bytes.toNat/4096).log2 := by unfold order at small; omega
  have pos := h.positive
  have right : 2^32 ≤ bytes.toNat/4096 := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) hi) (Nat.log2_self_le (by omega))
  have total := h.bound
  have origin : lo = 0 := BitVec.eq_of_toNat_eq (by change lo.toNat = 0; omega)
  have low := h.small origin
  omega

theorem alignedChunk : lo.toNat % chunkBytes (order lo bytes) = 0 := by
  have least := (aligned_iff lo (i := 12) (by decide)).mp h.aligned
  have top := h.capacity
  have left : order lo bytes ≤ lo.ctz.toNat-12 := Nat.min_le_left ..
  rw [show chunkBytes (order lo bytes) = 2^(order lo bytes+12) by rw [Nat.pow_add]; rfl]
  exact (aligned_iff lo (by omega)).mpr (by omega)

theorem fits : chunkBytes (order lo bytes) ≤ bytes.toNat := by
  have enough := h.positive
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mp
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (show order lo bytes ≤ (bytes.toNat/4096).log2 from Nat.min_le_right ..))
    (Nat.log2_self_le (by omega))

/-- No larger order fits the same interval at the same address. -/
theorem largest (size : chunkBytes i ≤ bytes.toNat) (align : lo.toNat % chunkBytes i = 0) :
    i ≤ order lo bytes := by
  have enough := h.positive
  have bySize : i ≤ (bytes.toNat/4096).log2 := by
    by_cases fits : i ≤ (bytes.toNat/4096).log2
    · exact fits
    have high := (Nat.log2_lt (n := bytes.toNat/4096) (by omega)).mp (Nat.lt_of_not_ge fits)
    exact False.elim (Nat.not_le_of_gt high ((Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr size))
  have top := h.maxOrder
  rw [show chunkBytes i = 2^(i+12) by rw [Nat.pow_add]; rfl] at align
  have bits := (aligned_iff lo (i := i+12) (by omega)).mp align
  exact Nat.le_min.mpr ⟨by omega,bySize⟩

end Range
end M0.Runtime.FrameAllocator.Buddy
