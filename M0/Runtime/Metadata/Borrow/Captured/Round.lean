import M0.Runtime.Metadata.Borrow.Captured.Supply

/-! Rounding in the inlined one-frame fast path. The compiler tests
the final byte, including when the cursor is the last aligned address
in the 64-bit address space. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL Pools Allocation

structure Round (x : PAddr) : Prop where
  below : (0xfffffffffffff000#64).ult x = false
  mask : (x + 4095) &&& 0xfffffffffffff000 = x
  bits : 4095 ||| (x + 4095) = x + 4095
  fits (limit : PAddr) : ((x + 4095).ult limit = true) ↔ x.toNat + 4096 ≤ limit.toNat

theorem Round.ofAligned {x : PAddr} (aligned : x.toNat % 4096 = 0) : Round x := by
  have high := x.isLt
  have bound : x.toNat + 4095 < 2^64 := by omega
  have last : (x + 4095).toNat = x.toNat + 4095 := Nat.mod_eq_of_lt bound
  refine ⟨?_,Request.exact_mask x aligned bound,?_,?_⟩
  · change decide (0xfffffffffffff000 < x.toNat) = false
    exact decide_eq_false (by omega)
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or,last]
    change 4095 ||| (x.toNat + 4095) = x.toNat + 4095
    have lo := Nat.or_mod_two_pow (a := 4095) (b := x.toNat + 4095) (n := 12)
    rw [show (x.toNat + 4095) % 2^12 = 4095 by omega] at lo
    have hi := Nat.or_div_two_pow (a := 4095) (b := x.toNat + 4095) (n := 12)
    rw [show 4095 / 2^12 = 0 by decide,Nat.zero_or] at hi
    change (4095 ||| (x.toNat + 4095)) % 4096 = 4095 at lo
    omega
  intro limit
  change decide ((x + 4095).toNat < limit.toNat) = true ↔ _
  rw [decide_eq_true_eq,last]
  omega

variable {b : BootConfig} {s : Cursors} {r : FreeRAM}

theorem Supply.roundLow (h : Supply b s r) : Round s.low.tail :=
  .ofAligned h.valid.low.aligned

theorem Supply.roundHigh (h : Supply b s r) : Round s.high.tail :=
  .ofAligned h.valid.upper.2.1

end M0.Runtime.Metadata.Borrow.Captured
