import M0.Runtime.Kspace.Table.Cursor.Spec

/-! The descriptor map bounds RAM below 32 TiB. Thus direct-map
addition cannot wrap, and the lowest possible upper address already
requires a level-three cursor. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace Range
variable {limit : PAddr}

theorem ofPlan {b : BootConfig} (p : Plan b) (cov : Descriptor.covered b) : Range b.limit := by
  have high := Buddy.limit p cov
  have bottom : 2^30 ≤ (M0.Regions.Normalize.layoutFor b).kernelEnd := by
    rw [← p.base,p.table_eq]
    decide +kernel
  have top := p.top.1
  have addr := p.end_le
  have al := p.valid.basePage
  have size := p.valid.sizePage
  have exactAddr : b.limit.toNat = b.ram.limit :=
    Nat.mod_eq_of_lt p.top.2
  unfold metaStart copyStart copiesStart at addr
  constructor <;> rw [exactAddr]
  · omega
  · omega
  unfold RamBank.limit
  omega

theorem endAt (h : Range limit) :
    (direct limit).toNat = 0xffff800000000000 + limit.toNat := by
  have := h.high
  change (0xffff800000000000 + limit.toNat) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem forward (h : Range limit) : (direct 0).ult (direct limit) = true := by
  rw [BitVec.ult_iff_toNat_lt,h.endAt]
  have := h.low
  change 0xffff800000000000 < _
  omega

theorem wideTest (limit : PAddr) :
    bcond .BNE (limit >>> 39) 0 = wide limit := by
  have eq : (limit >>> 39 = 0) ↔ limit.toNat < 2^39 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change limit.toNat / 2^39 = 0 ↔ _
    omega
  by_cases small : limit.toNat < 2^39
  · rw [eq.mpr small,wide,decide_eq_false (Nat.not_le_of_lt small)]
    rfl
  have ne : limit >>> 39 ≠ 0 := fun z => small (eq.mp z)
  simp [bcond,wide,Nat.le_of_not_gt small]
  exact ne

theorem thirdTest (h : Range limit) : bcond .BNE (limit >>> 30) 0 = true := by
  have ne : limit >>> 30 ≠ 0 := by
    intro e
    have value := congrArg BitVec.toNat e
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at value
    change limit.toNat / 2^30 = 0 at value
    have := h.low
    omega
  simp [bcond]
  exact ne

end Range

namespace Room
open Pool.Transfer

variable {d : Nat}
theorem slot (h : Room d) (i : Nat) (al : i % 8 = 0 := by decide)
    (hi : i+8 ≤ 328 := by decide) :
    Slots.valid (Stack.addr d + BitVec.ofNat 64 i) ∧
      (physical (Stack.addr d + BitVec.ofNat 64 i)).toNat = initStackPA.toNat + (d + i) := by
  rw [Stack.plus]
  have := h.aligned
  have := h.upper
  exact Slots.slot _ (by omega) (by omega)

end Room

end M0.Runtime.Kspace.Table.Cursor
