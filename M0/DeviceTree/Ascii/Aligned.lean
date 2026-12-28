import M0.DeviceTree.Ascii.Cursor

/-! Arithmetic behind the pair-load test and its unsigned loop bound. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

theorem clear (p : PAddr) : (p &&& (-8)).toNat % 8 = 0 := by
  have eq : (p &&& (-8)) &&& 7 = 0 := by
    rw [BitVec.and_assoc,show ((-8 : PAddr) &&& 7) = 0#64 by decide, BitVec.and_zero]
    rfl
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_and] at h
  change (p &&& (-8)).toNat &&& (2^3 - 1) = 0 at h
  rw [Nat.and_two_pow_sub_one_eq_mod] at h
  exact h

theorem aligned {p : PAddr} {i : Nat} (h : low p i = 0) : (atByte p i).toNat % 8 = 0 := by
  have h' := congrArg BitVec.toNat h
  rw [low,BitVec.toNat_and] at h'
  change (delta p - idx i).toNat &&& (2^3 - 1) = 0 at h'
  rw [Nat.and_two_pow_sub_one_eq_mod] at h'
  have eq : (delta p - idx i) + atByte p i = (p+7) &&& (-8) := by
    unfold atByte delta
    rw [BitVec.add_comm p (idx i),← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.sub_add_cancel]
  have a := clear (p+7)
  rw [← eq,BitVec.toNat_add] at a
  change (delta p - idx i).toNat % 8 = 0 at h'
  omega

theorem again {p : PAddr} {i : Nat} (h : (atByte p i).toNat % 8 = 0) :
    (atByte p (i+16)).toNat % 8 = 0 := by
  have eq : atByte p (i+16) = atByte p i + 16 := by
    simp [atByte,idx,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq,BitVec.toNat_add]
  change ((atByte p i).toNat + 16) % 2^64 % 8 = 0
  omega

def threshold (x : PAddr) : PAddr :=
  (((if x.ult (x+(-15)) then 1 else 0) : PAddr) + (-1)) &&& (x+(-15))

theorem threshold_eq {n : Nat} (h : n < 2^64) : threshold (idx n) = idx (n-15) := by
  have val : (idx n + (-15)).toNat = (n + (2^64-15)) % 2^64 := by
    rw [BitVec.toNat_add,idx_eq h]
    rfl
  unfold threshold
  rw [BitVec.ult_eq_decide,idx_eq h,val]
  by_cases less : n < 15
  · rw [decide_eq_true (by omega),ite_eq_left (rfl : true = true),show (1 : PAddr) + (-1) = 0#64 by decide,
      BitVec.zero_and,show n-15 = 0 by omega]
    rfl
  rw [decide_eq_false (by omega)]
  change BitVec.allOnes 64 &&& _ = _
  rw [BitVec.allOnes_and]
  apply BitVec.eq_of_toNat_eq
  rw [val,idx_eq (by omega)]
  omega

end M0.Runtime.Ascii
