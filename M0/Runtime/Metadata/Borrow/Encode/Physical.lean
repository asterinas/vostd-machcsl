import M0.Runtime.Metadata.Borrow.Encode.Spec
import M0.Runtime.Metadata.Borrow.Setup.Spec

/-! The emitted pointer guard and address mask require a representable
page number and page alignment. Their arithmetic does not depend on how
the allocator selected the page or on its position relative to the image. -/
namespace M0.Runtime.Metadata.Borrow.Encode
open MachCSL Allocation

structure Fits (a : PAddr) : Prop where
  top : a.toNat < 2^54
  aligned : a.toNat % 4096 = 0

namespace Fits
variable {a : PAddr} {b : BootConfig}

theorem mapped (bound : a.toNat + 4096 ≤ linearLimit) (aligned : a.toNat % 4096 = 0) :
    Fits a := ⟨by unfold linearLimit at bound; omega,aligned⟩

theorem page (h : Page b a) : Fits a := mapped h.bound h.aligned

theorem guard (page : Fits a) : Encode.guardMask &&& a = 0 := by
  have bound := page.top
  have aligned := page.aligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (0xffc00000000003ff &&& a.toNat) = 0
  have high := Nat.and_div_two_pow (a := 0xffc00000000003ff) (b := a.toNat) (n := 54)
  rw [show a.toNat / 2^54 = 0 by omega,Nat.and_zero] at high
  have low := Nat.and_mod_two_pow (a := 0xffc00000000003ff) (b := a.toNat) (n := 54)
  rw [show 0xffc00000000003ff % 2^54 = 2^10-1 by decide,Nat.and_comm (2^10-1),
    Nat.and_two_pow_sub_one_eq_mod] at low
  omega

private theorem bits {x mask : Nat} (lo width : Nat)
    (low : mask % 2^lo = 0) (high : mask / 2^lo = 2^width-1)
    (bound : x / 2^lo < 2^width) :
    x &&& mask = 2^lo * (x / 2^lo) := by
  have rem := Nat.and_mod_two_pow (a := x) (b := mask) (n := lo)
  have div := Nat.and_div_two_pow (a := x) (b := mask) (n := lo)
  rw [low,Nat.and_zero] at rem
  rw [high,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt bound] at div
  exact (Nat.mod_add_div (x &&& mask) (2^lo) |>.symm).trans (by rw [rem,div,Nat.zero_add])

theorem encoded (page : Fits a) : (Encode.encoded a 0).toNat = a.toNat / 4 + 1 := by
  have bound := page.top
  have aligned := page.aligned
  rw [Encode.encoded,show Encode.flagBits 0 = 0#64 by decide,BitVec.zero_or,Encode.pageBits,
    BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rw [bits 10 42 (by decide) (by decide) (by omega)]
  change (1024 * (a.toNat / 4 / 1024) + 1) % 2^64 = _
  omega

theorem pointer (page : Fits a) :
    Encode.encoded a 0 = kPtr ((a >>> 12).setWidth 44) := by
  apply BitVec.eq_of_toNat_eq
  rw [encoded page,kPtr,mkPte,BitVec.toNat_append,BitVec.toNat_append,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt ptrFlags.isLt]
  have bound := page.top
  have aligned := page.aligned
  rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change _ = (((0 ||| a.toNat / 2^12 % 2^44) <<< 2 ||| 0) <<< 8 + 1)
  rw [Nat.zero_or,Nat.or_zero,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

theorem decode (page : Fits a) :
    ((Encode.encoded a 0) <<< 2) &&& Setup.ppnMask = a := by
  have bound := page.top
  have aligned := page.aligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,encoded page]
  rw [bits 12 44 (by decide) (by decide) (by omega)]
  omega

end Fits
end M0.Runtime.Metadata.Borrow.Encode
