import M0.Runtime.Metadata.Borrow.Captured.Pointer

/-! Low bits of newly installed pointers. Use the arithmetic encoding
directly for both the valid-bit and the non-leaf tests. -/
namespace M0.Runtime.Metadata.Borrow.Segment
open MachCSL Allocation

variable {b : BootConfig} {a : PAddr}

private theorem masked (page : Page b a) (mask : Nat) (small : mask < 16) :
    (Encode.encoded a 0).toNat &&& mask = 1 &&& mask := by
  have align := page.aligned
  rw [Captured.encoded page]
  have rem := Nat.and_mod_two_pow (a := a.toNat / 4 + 1) (b := mask) (n := 4)
  have div := Nat.and_div_two_pow (a := a.toNat / 4 + 1) (b := mask) (n := 4)
  rw [show (a.toNat / 4 + 1) % 2^4 = 1 by omega,Nat.mod_eq_of_lt small] at rem
  rw [Nat.div_eq_of_lt small,Nat.and_zero] at div
  omega

theorem validPointer (page : Page b a) : Encode.encoded a 0 &&& 1 = 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact masked page 1 (by decide)

theorem nonleaf (page : Page b a) : Encode.encoded a 0 &&& 14 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact masked page 14 (by decide)

end M0.Runtime.Metadata.Borrow.Segment
