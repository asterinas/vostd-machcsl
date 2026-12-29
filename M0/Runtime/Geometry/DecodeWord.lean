import M0.Runtime.Geometry.DecodeCall

/-! The u32 routine uses a signed load for the low byte and SLLIW
for the high byte. Only the low 32 bits of its result survive the
caller's SLLI/SRLI pair, including addresses above 2 GiB. -/
variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.Geometry.BigEndian M0.Runtime.Allocation
open Fdt (Cells Widths)

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def zero32 (x : Addr) := (x <<< 32) >>> 32

def clean : Cells → Addr → Addr
  | .one => zero32
  | .two => id

structure Four where
  a : BitVec 8
  b : BitVec 8
  c : BitVec 8
  d : BitVec 8

namespace Four

def fromFile (dt : File) (j : Nat) : Four :=
  ⟨Dtb.byte dt (j+0),Dtb.byte dt (j+1),Dtb.byte dt (j+2),Dtb.byte dt (j+3)⟩

def top (x : Four) := BitVec.signExtend 64 ((u x.a).extractLsb' 0 32 <<< 24)
def low (x : Four) := x.d.signExtend 64 &&& 255

def raw (x : Four) : Addr :=
  (x.low ||| (u x.c <<< 8)) ||| (x.top ||| (u x.b <<< 16))

def value (x : Four) := (x.a ++ x.b ++ x.c ++ x.d).setWidth 64

private theorem zero_bit (x : Addr) (j : Nat) (hj : j < 64) :
    (zero32 x).getLsbD j = (decide (j < 32) && x.getLsbD j) := by
  simp only [zero32,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
  simp [show 32+j < 64 ↔ j < 32 by omega,show ¬32+j < 32 by omega]

private theorem low_eq (x : Four) : x.low = u x.d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have mask : (255 : Addr) = (BitVec.allOnes 8).setWidth 64 := by decide
  rw [low,mask,BitVec.getLsbD_and,BitVec.getLsbD_signExtend,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes,u,BitVec.getLsbD_setWidth]
  by_cases bound : j < 8
  · simp [bound,hj]
  simp [bound,hj,BitVec.getLsbD_of_ge x.d j (Nat.le_of_not_lt bound)]

theorem decoded (x : Four) : zero32 x.raw = x.value := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [zero_bit _ _ hj]
  by_cases bound : j < 32
  · rw [raw,low_eq,value,BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or]
    simp only [top,u,BitVec.getLsbD_or,BitVec.getLsbD_signExtend,ite_eq_left bound,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
      Nat.zero_add,decide_eq_true bound,decide_eq_true hj,Bool.true_and]
    simp [show j - 24 < 32 by omega,Bool.or_comm,Bool.or_assoc]
  rw [value,BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge _ _ (show 32 ≤ j from Nat.le_of_not_lt bound)]
  simp [bound]

theorem file (dt : File) (j : Nat) : (fromFile dt j).value.toNat = Fdt.be dt j 4 := by
  have hb (k : Nat) : dt.byte k < 2^8 := by
    unfold Binary.File.byte
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  simp only [value,fromFile,Dtb.byte,BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_ofNat,Nat.add_zero,Nat.mod_eq_of_lt (hb _),Fdt.be]
  have := hb j
  have := hb (j+1)
  have := hb (j+2)
  have := hb (j+3)
  omega

end Four

structure Quartet (bank : RamBank) (m : Memory) (ptr : PAddr) (x : Four) : Prop where
  a : ByteAt bank m (ptr + 0) x.a
  b : ByteAt bank m (ptr + 1) x.b
  c : ByteAt bank m (ptr + 2) x.c
  d : ByteAt bank m (ptr + 3) x.d

theorem quartetFile {bank : RamBank} {m : Memory} {pa : PAddr} {dt : File}
    (hr : bank.contains pa dt.size) (mapped : pa.toNat + dt.size ≤ 2^39)
    (sep : View.separated m) (has : View.hasSpan m (blob pa dt))
    (j : Nat) (hj : j+4 ≤ dt.size) :
    Quartet bank m (Rust.linearVA pa + BitVec.ofNat 64 j) (Four.fromFile dt j) := by
  have h (n : Nat) (hn : n < 4) := byteFile hr mapped sep has (j+n) (by omega)
  simp only [BitVec.ofNat_add,← BitVec.add_assoc] at h
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

end M0.Runtime.Geometry.Decode
