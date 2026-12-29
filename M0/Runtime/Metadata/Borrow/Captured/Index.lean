import M0.Runtime.Metadata.DescriptorComplete

/-! The descriptor loop maps consecutive pages in the Sv48 metadata
window. Any complete descriptor initialization fits in a single root
entry, even when the end of RAM exceeds the bootstrap direct map. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early Allocation FrameMeta

set_option maxHeartbeats 750000
set_option maxRecDepth 16384

/-- The walker masks a byte offset into a page of 512 doublewords. -/
theorem pteOffset (va : PAddr) (shift : Nat) :
    ((va >>> shift) &&& 4088).toNat = va.toNat / 2^(shift+3) % 512 * 8 := by
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change (va.toNat / 2^shift &&& 4088) = _
  have high := Nat.and_div_two_pow (a := va.toNat / 2^shift) (b := 4088) (n := 3)
  have low := Nat.and_mod_two_pow (a := va.toNat / 2^shift) (b := 4088) (n := 3)
  rw [show 4088 / 2^3 = 2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    Nat.div_div_eq_div_mul,← Nat.pow_add] at high
  rw [show 4088 % 2^3 = 0 by decide,Nat.and_zero] at low
  omega

variable {b : BootConfig} {i : PAddr}

def pageNo (b : BootConfig) (i : PAddr) := b.ram.base / 0x40000 + i.toNat

def target (b : BootConfig) (i : PAddr) : PAddr :=
  (i <<< 12) + 0xffffe00000000000#64 + ((trackedStart b >>> 12) <<< 6)

theorem pageBound (p : Plan b) (map : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    pageNo b i < 2^27 := by
  have base := p.bottom
  rw [p.table_eq] at base
  have lo := Descriptor.above p
  have size := (Descriptor.sizes p.valid).2.2.1
  change i.toNat < (Descriptor.pages b).toNat at hi
  rw [size,pageCount] at hi
  unfold Descriptor.covered linearLimit at map
  unfold pageNo
  omega

theorem address (p : Plan b) (map : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    (target b i).toNat = 0xffffe00000000000 + pageNo b i * 4096 := by
  have bound := pageBound p map hi
  unfold pageNo at bound ⊢
  have shift : (i <<< 12).toNat = i.toNat * 4096 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have offset : ((trackedStart b >>> 12) <<< 6).toNat = b.ram.base / 0x40000 * 4096 := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    unfold trackedStart trackedBase
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b.ram.base / 0x40000 * 0x40000 < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have middle : ((i <<< 12) + 0xffffe00000000000#64).toNat =
      i.toNat * 4096 + 0xffffe00000000000 := by
    rw [BitVec.toNat_add,shift,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold target
  rw [BitVec.toNat_add,middle,offset,Nat.mod_eq_of_lt (by omega)]
  omega

theorem rootOffset (p : Plan b) (map : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    (((i <<< 12) + 0xffffe00000000000#64 + ((trackedStart b >>> 12) <<< 6)) >>> 36) &&& 4088 =
      (448*8 : PAddr) := by
  apply BitVec.eq_of_toNat_eq
  change ((target b i >>> 36) &&& 4088).toNat = 448*8
  rw [pteOffset,address p map hi]
  have bound := pageBound p map hi
  omega

end M0.Runtime.Metadata.Borrow.Captured
