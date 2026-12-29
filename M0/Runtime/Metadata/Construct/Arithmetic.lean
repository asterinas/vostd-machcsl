import M0.Runtime.Metadata.Scan.Geometry
import M0.Runtime.Metadata.Fill.Spec

/-! Arithmetic of the frame counter and the inverse descriptor address
calculation. All bounds follow from the endpoints of a segment. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL Allocation Borrow
open Scan (Interval)

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

def length (x : Interval) := (x.hi.toNat - x.lo.toNat) / 4096
def frame (x : Interval) (j : Nat) := x.lo + BitVec.ofNat 64 (4096*j)
def remaining (x : Interval) (j : Nat) := BitVec.ofNat 64 (length x - j)

structure SpanOK (b : BootConfig) (x : Interval) : Prop extends Scan.Bounds b x where
  nonempty : x.lo < x.hi

namespace SpanOK
variable {b : BootConfig} {x : Interval} {j k : Nat} (h : SpanOK b x)
include h

theorem size : x.hi.toNat = x.lo.toNat + 4096 * length x := by
  have a := h.loAligned
  have b := h.hiAligned
  have c : x.lo.toNat < x.hi.toNat := h.nonempty
  unfold length
  omega

theorem positive : 0 < length x := by
  have lt : x.lo.toNat < x.hi.toNat := h.nonempty
  have := h.size
  omega

theorem address (hj : j ≤ length x) : (frame x j).toNat = x.lo.toNat + 4096 * j := by
  have := h.size
  have hi := x.hi.isLt
  rw [frame,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem stop : frame x (length x) = x.hi :=
  BitVec.eq_of_toNat_eq ((h.address (Nat.le_refl _)).trans h.size.symm)

theorem inside (hj : j < length x) : x.contains (frame x j) := by
  rw [Interval.contains,BitVec.le_def,BitVec.lt_def,h.address (Nat.le_of_lt hj)]
  have := h.size
  omega

theorem page (hj : j < length x) : Slot.Frame b (frame x j) := by
  apply h.toBounds.frame (h.inside hj)
  rw [h.address (Nat.le_of_lt hj)]
  have := h.loAligned
  omega

theorem distinct (hj : j < k) (hk : k < length x) : frame x j ≠ frame x k := by
  intro eq
  have := congrArg BitVec.toNat eq
  rw [h.address (by omega),h.address (by omega)] at this
  omega

theorem locate {a : PAddr} (hit : x.contains a) (aligned : a.toNat % 4096 = 0) :
    ∃ j, j < length x ∧ frame x j = a := by
  refine ⟨(a.toNat-x.lo.toNat)/4096,?_⟩
  rw [Interval.contains,BitVec.le_def,BitVec.lt_def] at hit
  have first := h.loAligned
  have full := h.size
  constructor
  · omega
  apply BitVec.eq_of_toNat_eq
  rw [h.address (by omega)]
  omega

theorem countValue :
    (x.hi - x.lo) >>> 12 = BitVec.ofNat 64 (length x) := by
  apply BitVec.eq_of_toNat_eq
  have lt : x.lo.toNat < x.hi.toNat := h.nonempty
  have upper := x.hi.isLt
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub,BitVec.toNat_ofNat]
  unfold length
  omega

omit h in
theorem dec (hj : j < length x) : remaining x j + (-1) = remaining x (j+1) := by
  unfold remaining
  rw [← show length x - (j+1) + 1 = length x - j by omega,BitVec.ofNat_add]
  simp [BitVec.add_assoc]

theorem zero (hj : j ≤ length x) :
    (remaining x j == 0) = decide (length x = j) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,remaining,BitVec.toNat_ofNat]
  change (length x-j) % 2^64 = 0 ↔ _
  have upper := x.hi.isLt
  have := h.size
  omega

theorem inverse : (Unused.cursor x.lo <<< 6) + Fill.increment = x.lo := by
  apply BitVec.eq_of_toNat_eq
  have base := h.loAligned
  have lt := x.lo.isLt
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Unused.cursor,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change ((((x.lo.toNat / 64) + 0xffffe00000000000) % 2^64 * 64) % 2^64 +
    0x8000000000000) % 2^64 = x.lo.toNat
  omega

end SpanOK

theorem frameZero (x : Interval) : frame x 0 = x.lo := by simp [frame]

theorem frameStep (x : Interval) (j : Nat) : frame x j + 4096 = frame x (j+1) := by
  rw [frame,frame,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

end M0.Runtime.Metadata.Construct
