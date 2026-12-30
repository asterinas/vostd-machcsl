import M0.Runtime.Kspace.Pool.Balance.Spec

/-! Interpret the machine thresholds as byte amounts in the OSDK
allocator. In particular, entering balance_to is possible even when
the requested redistribution is smaller than one physical frame. -/
namespace M0.Runtime.Kspace.Pool.Balance.Inputs
open MachCSL

variable (p : Inputs)

theorem share_nat : p.share.toNat = p.total.toNat / p.cpus.toNat := by
  rw [share,BitVec.toNat_udiv,BitVec.toNat_setWidth,Nat.mod_eq_of_lt]
  exact Nat.lt_trans p.cpus.isLt (by decide)

theorem half_nat : p.half.toNat = p.share.toNat / 2 := by
  rw [half,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem lower_nat : p.lower.toNat = p.half.toNat / 8 := by
  rw [lower,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,half_nat,Nat.div_div_eq_div_mul]

theorem upper_nat : p.upper.toNat = p.half.toNat * 2 := by
  have mask : p.upper = p.half <<< 1 :=
    (BitVec.shiftLeft_ushiftRight (x := p.share) (n := 1)).symm
  have bound := p.share.isLt
  rw [mask,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt]
  rw [half_nat]
  omega

theorem empty (h : p.held = 0) : p.move =
    if 16 ≤ p.total.toNat / p.cpus.toNat then some true else none := by
  simp only [move,h,BitVec.le_def,upper_nat,lower_nat,half_nat,share_nat,
    show (0 : PAddr).toNat = 0 from rfl,ite_true]
  repeat' first | split | rfl | omega

theorem pages_empty (h : p.held = 0) :
    (p.pages true).toNat = (p.total.toNat / p.cpus.toNat) / 8192 := by
  rw [pages,delta,ite_eq_left rfl,h,show p.half - 0 = p.half from BitVec.sub_zero _,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,half_nat,share_nat,Nat.div_div_eq_div_mul]

/-- The zero-page case comes from 32-bit subtraction before the
order is converted to usize. It is not the RV64 all-ones value. -/
theorem subpage (h : p.held = 0) (min : 16 ≤ p.total.toNat / p.cpus.toNat)
    (small : p.total.toNat / p.cpus.toNat < 8192) :
    p.move = some true ∧ p.order true = 0xffffffff := by
  have zero : p.pages true = 0 := BitVec.eq_of_toNat_eq ((p.pages_empty h).trans (Nat.div_eq_of_lt small))
  exact ⟨(p.empty h).trans (ite_eq_left min),by rw [order,ite_eq_left zero]⟩

end M0.Runtime.Kspace.Pool.Balance.Inputs
