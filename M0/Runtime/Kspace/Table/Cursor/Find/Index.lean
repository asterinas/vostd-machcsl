import M0.Runtime.Kspace.Table.Cursor.Find.Spec

/-! Direct-map root indices. The cursor compares the last *included*
address against the start of the map after deciding the lock level. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {bank : RamBank} {root limit first : PAddr} {f : Bytes}

def index (v : PAddr) : PAddr := (v >>> 39) &&& 511

theorem atDirect {v : PAddr} {n : Nat} (atV : v.toNat = 0xffff800000000000 + n)
    (_small : n < 2^47) : index v = BitVec.ofNat 64 (256 + n / 2^39) := by
  apply BitVec.eq_of_toNat_eq
  rw [index,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,atV,
    BitVec.toNat_ofNat]
  change ((0xffff800000000000 + n) / 2^39 &&& (2^9-1)) = (256 + n / 2^39) % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lastIndex (h : Range limit) :
    index (direct limit + (-1)) = BitVec.ofNat 64 (256 + (limit.toNat - 1) / 2^39) := by
  have lo := h.low
  have hi := h.high
  apply atDirect _ (by omega)
  have pos : (1 : PAddr) ≤ direct limit := by
    rw [BitVec.le_def,h.endAt]
    change 1 ≤ _
    omega
  rw [BitVec.add_neg_eq_sub,BitVec.toNat_sub_of_le pos,h.endAt]
  change (0xffff800000000000 + limit.toNat) - 1 = _
  omega

theorem narrow (h : Range limit) (small : wide limit = false) :
    index (direct limit + (-1)) = 256 := by
  have notLarge := of_decide_eq_false small
  rw [lastIndex h,Nat.div_eq_of_lt (show limit.toNat - 1 < 2^39 by omega)]
  rfl

theorem compare (limit : PAddr) : bcond .BGEU (level limit) 4 = wide limit := by
  unfold level
  cases wide limit <;> rfl

end M0.Runtime.Kspace.Table.Cursor.Find
