import M0.Runtime.Kspace.Pool.Search.Code

/-! The loop keeps a signed byte displacement, the count-word address
and the preceding order. Only the small order arithmetic is finite.
All addresses, count words and memory contents remain symbolic. -/
namespace M0.Runtime.Kspace.Pool.Search
open MachCSL LeanRV64D M0.Early

def previous (i : Nat) := BitVec.ofNat 64 (i-1)
def delta (n i : Nat) := offset (i-1) - offset (n-1)

namespace Arithmetic

variable {n i : Nat}

theorem bounds (h : n ≤ 32) :
    (bound n).signExtend 64 = previous n ∧
    (lastOff n).signExtend 64 = offset (n-1) ∧
    (-lastOff n).signExtend 64 = -offset (n-1) :=
  (by decide +kernel : ∀ j : Fin 33, let k := j.val
    (bound k).signExtend 64 = previous k ∧
    (lastOff k).signExtend 64 = offset (k-1) ∧
    (-lastOff k).signExtend 64 = -offset (k-1)) ⟨n,by omega⟩

theorem order (lt : i < n) (cap : n ≤ 32) :
    bcond .BLTU (previous n) (BitVec.ofNat 64 i) = false := by
  simp only [bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not,previous,BitVec.toNat_ofNat]
  omega

theorem pass (lo : 0 < i) (lt : i < n) (cap : n ≤ 32) :
    bcond .BGEU (previous (n-1)) (previous i) = true := by
  simp only [bcond,BitVec.ult_eq_decide,Bool.not_eq_true',decide_eq_false_iff_not,
    previous,BitVec.toNat_ofNat]
  omega

private theorem smallOffset (h : i ≤ 32) : (offset i).toNat = 32 * i :=
  (by decide +kernel : ∀ j : Fin 33, (offset j.val).toNat = 32 * j.val) ⟨i,by omega⟩

theorem last (lt : i < n) (cap : n ≤ 32) :
    bcond .BEQ (offset i) (offset (n-1)) = decide (i+1 = n) := by
  rw [bcond,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,
    smallOffset (by omega),smallOffset (by omega)]
  omega

theorem running (lt : i < n) (cap : n ≤ 32) :
    bcond .BNE (delta n (i+1)) 0 = decide (i+1 < n) := by
  rw [bcond,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,delta,Nat.add_sub_cancel,
    Ne,BitVec.sub_eq_iff_eq_add, show (0 : PAddr) + offset (n-1) = offset (n-1) from BitVec.zero_add _,
    ← BitVec.toNat_inj,smallOffset (by omega),smallOffset (by omega)]
  omega

private theorem steps (h : i < 32) :
    offset (i+1) = offset i + 32 ∧
    (0 < i → offset (i-1) + 32 = offset i ∧ previous i + 1 = BitVec.ofNat 64 i) :=
  (by decide +kernel : ∀ j : Fin 32, let k := j.val
    offset (k+1) = offset k + 32 ∧
    (0 < k → offset (k-1) + 32 = offset k ∧ previous k + 1 = BitVec.ofNat 64 k)) ⟨i,h⟩

theorem increment (lo : 0 < i) (h : i < 32) :
    previous i + 1 = BitVec.ofNat 64 i := ((steps h).2 lo).2

theorem displacement (lo : 0 < i) (h : i < 32) (n : Nat) :
    delta n i + 32 = delta n (i+1) := by
  rw [delta,delta,Nat.add_sub_cancel,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    BitVec.add_comm (-offset (n-1)) 32,← BitVec.add_assoc,
    ((steps h).2 lo).1,BitVec.sub_eq_add_neg]

theorem base (a : PAddr) (h : i < 32) :
    a + offset i + 48 = countVA a (i+1) := by
  rw [countVA,(steps h).1,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem pointer (a : PAddr) (h : i < 32) :
    countVA a i + 32 = countVA a (i+1) := by
  rw [countVA,BitVec.add_assoc]
  exact base a h

end Arithmetic
end M0.Runtime.Kspace.Pool.Search
