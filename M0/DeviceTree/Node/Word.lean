import M0.DeviceTree.Node.Header

/-! A property header contains two big-endian words. The compiler builds
each via a signed high byte, masks and shifts. The final logical shift
removes the sign extension. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Rust.Fdt
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

structure Four where
  a : BitVec 8
  b : BitVec 8
  c : BitVec 8
  d : BitVec 8

namespace Four

def low (x : Four) := (u x.b <<< 8) ||| u x.a
def high (x : Four) := (sx x.d <<< 24) ||| (u x.c <<< 16)
def raw (x : Four) := x.high ||| x.low
def partialWord (x : Four) := (x.raw <<< 24) ||| ((u x.c <<< 8) ||| (sx x.d &&& 0xff#64))
def assembled (x : Four) := x.partialWord ||| ((x.raw &&& 0xff00#64) <<< 8)
def value (x : Four) := x.a ++ x.b ++ x.c ++ x.d

theorem byte1 (x : Four) : x.raw &&& 0xff00#64 = u x.b <<< 8 := by
  rw [show 0xff00#64 = BitVec.setWidth 64 (BitVec.allOnes 8) <<< 8 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [raw, low, high, sx, u, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases lo : i < 8
  · simp [lo]
  by_cases mid : i < 16
  · simp [lo, mid, show i < 24 by omega, hi, show i - 8 < 8 by omega,
      show i - 8 < 64 by omega, BitVec.getLsbD_of_ge x.a _ (Nat.le_of_not_lt lo)]
  simp [hi, lo, show ¬ i - 8 < 8 by omega, BitVec.getLsbD_of_ge x.b (i-8) (by omega)]

theorem byte0 (x : Four) :
    BitVec.setWidth 32 (x.raw <<< 24) = BitVec.setWidth 32 (u x.a <<< 24) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bound : i - 24 < 8 := by omega
  simp only [raw, low, high, sx, u, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  simp [bound, show i-24 < 16 by omega, show i-24 < 24 by omega]

theorem decoded (x : Four) : (x.assembled <<< 32) >>> 32 = BitVec.setWidth 64 x.value := by
  have full : BitVec.setWidth 32 x.assembled = x.value := by
    have pack : highBytes x.a x.b ||| lowBytes x.c x.d = BitVec.setWidth 64 x.value := by
      unfold highBytes lowBytes value
      rw [mask_byte, BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or,
        ← BitVec.or_assoc]
    have h := congrArg (BitVec.setWidth 32) pack
    rw [truncate_u] at h
    conv => lhs; rw [assembled, partialWord, byte1, ← BitVec.shiftLeft_add]
    conv => rhs; rw [← h, highBytes, lowBytes]
    simp only [BitVec.setWidth_or, byte0, Nat.reduceAdd]
    conv => lhs; rw [BitVec.or_assoc]
    conv => rhs; rw [BitVec.or_assoc]
    exact congrArg (fun y => BitVec.setWidth 32 (u x.a <<< 24) ||| y) (BitVec.or_comm _ _)
  conv => rhs; rw [← full]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hlt : 32 + i < 64 ↔ i < 32 := by omega
  simp [show ¬32 + i < 32 by omega, hlt, hi]

def bytes (dt : File) (j : Nat) : Four :=
  ⟨Dtb.byte dt (j+0), Dtb.byte dt (j+1), Dtb.byte dt (j+2), Dtb.byte dt (j+3)⟩

theorem word (dt : File) (j : Nat) : (bytes dt j).value.toNat = Fdt.word dt j := by
  have hb (k : Nat) : dt.byte k < 2^8 := by
    unfold Binary.File.byte
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  simp only [value, bytes, Dtb.byte, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hb _), Fdt.word, Fdt.be, Nat.add_zero]
  omega

end Four
end M0.Runtime.Node.Property
