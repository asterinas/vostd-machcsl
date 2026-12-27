import M0.DeviceTree.Parser.RustFdtBase

/-! Relate the register calculations to the big-endian DTB format.
In particular the constructor's total size is assembled using SLLIW,
which sign extends. Its checks are unsigned and the final slice length
is explicitly zero extended again. -/

namespace M0.Rust.Fdt

open M0.Bare

set_option maxHeartbeats 1200000

abbrev u (b : BitVec 8) : Addr := BitVec.setWidth 64 b
abbrev sx (b : BitVec 8) : Addr := BitVec.signExtend 64 b

def highBytes (a b : BitVec 8) : Addr :=
  (u a <<< 24) ||| (u b <<< 16)

def lowBytes (c d : BitVec 8) : Addr :=
  (u c <<< 8) ||| (sx d &&& 0xff#64)

def sizeValue (h : Header) : Addr :=
  lowBytes (h 6) (h 7) ||| (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (u (h 4)) <<< 24) |||
    (u (h 5) <<< 16))

theorem mask_byte (b : BitVec 8) : sx b &&& 0xff#64 = u b := by
  rw [show 0xff#64 = BitVec.setWidth 64 (BitVec.allOnes 8) by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sx, u, BitVec.getLsbD_and, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h : i < 8
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge b _ (Nat.le_of_not_gt h)]

theorem packed (h : Header) (i : Nat) :
    highBytes (h (4 * i)) (h (4 * i + 1)) ||| lowBytes (h (4 * i + 2)) (h (4 * i + 3)) =
    BitVec.setWidth 64 (word h i) := by
  unfold highBytes lowBytes word
  rw [mask_byte, BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or,
    ← BitVec.or_assoc]

theorem truncate_signed (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega,
    decide_true, Bool.true_and, ↓reduceIte]

theorem truncate_u (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem size_low (h : Header) : BitVec.setWidth 32 (sizeValue h) = word h 1 := by
  have hpack := congrArg (BitVec.setWidth 32) (packed h 1)
  rw [truncate_u] at hpack
  rw [← hpack]
  change BitVec.setWidth 32 (sizeValue h) =
    BitVec.setWidth 32 (highBytes (h 4) (h 5) ||| lowBytes (h 6) (h 7))
  unfold sizeValue highBytes
  rw [BitVec.or_comm (lowBytes _ _)]
  simp only [BitVec.setWidth_or, truncate_signed, BitVec.setWidth_shiftLeft_of_le (by decide : 32 ≤ 64)]
  rw [BitVec.setWidth_eq_extractLsb' (x := u (h 4)) (by decide : 32 ≤ 64)]

theorem size_ge (h : Header) (ha : Accepts h) : 40 ≤ (sizeValue h).toNat := by
  have hs := ha.size
  rw [← size_low, BitVec.toNat_setWidth] at hs
  exact Nat.le_trans hs (Nat.mod_le _ _)

theorem slice_size (h : Header) :
    (sizeValue h <<< 32) >>> 32 = BitVec.setWidth 64 (word h 1) := by
  rw [← size_low]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hlt : 32 + i < 64 ↔ i < 32 := by omega
  simp [show ¬32 + i < 32 by omega, hlt, hi]

theorem magic_bytes (h : Header) (ha : Accepts h) :
    h 0 = 0xd0 ∧ h 1 = 0x0d ∧ h 2 = 0xfe ∧ h 3 = 0xed := by
  have hm : (h 0 ++ h 1 ++ h 2 ++ h 3 : BitVec 32) = 0xd00dfeed#32 := ha.magic
  have a := congrArg (BitVec.extractLsb' 24 8) hm
  have b := congrArg (BitVec.extractLsb' 16 8) hm
  have c := congrArg (BitVec.extractLsb' 8 8) hm
  have d := congrArg (BitVec.extractLsb' 0 8) hm
  rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_append_eq_of_le (by decide),
    BitVec.extractLsb'_append_eq_left] at a
  rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_append_eq_of_le (by decide),
    BitVec.extractLsb'_append_eq_right] at b
  rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_append_eq_right] at c
  rw [BitVec.extractLsb'_append_eq_right] at d
  exact ⟨a, b, c, d⟩

end M0.Rust.Fdt
