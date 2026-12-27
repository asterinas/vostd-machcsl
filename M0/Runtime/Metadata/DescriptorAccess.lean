import M0.Runtime.Metadata.DescriptorRegion

/-! The physical bank may extend past the bootstrap linear window.
The exact bound for the initialization loop depends on the selected
cursor and the bytes used by the tracked descriptors. -/

namespace M0.Runtime.Input
open MachCSL M0.Early M0.Regions.Normalize Metadata.Descriptor Geometry

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

/-- The allocator can start at the exclusive end of the linear map
when the rounded DTB ends exactly there. -/
theorem descriptorStart (h : Suitable i.config) :
    (selectedCursor i.config).tail.toNat ≤ Allocation.linearLimit := by
  by_cases low : lowRoom i.config
  · exact Nat.le_trans (Nat.le_add_right _ _) (lowCovered low)
  have boundary : (layoutFor i.config).dtbEnd ≤ 2^39 := by
    have dt := h.mapped
    have page : i.config.dtbStart % 4096 = 0 := (i.validLayout h).dtbPage
    change i.config.dtbStart + RegionLayout.pageBytes i.config.dtbBytes ≤ _
    unfold RegionLayout.pageBytes
    omega
  rw [selectedCursor,ite_eq_right low]
  change (Pools.highStart (layoutFor i.config)).toNat ≤ 2^39
  rw [Pools.highStart,BitVec.toNat_ofNat]
  apply Nat.le_trans (Nat.mod_le ..)
  split
  · unfold Pools.lastBase
    omega
  split <;> decide

/-- A high allocation ending inside the window suffices. In particular
any fitting allocation before the DTB satisfies the loop condition. -/
theorem descriptorCovered (h : Suitable i.config)
    (bound : (selectedCursor i.config).limit.toNat ≤ Allocation.linearLimit) :
    covered i.config := by
  have len := used i.config
  have fits := (i.descriptorFits h).2.2.2.2
  exact Nat.le_trans (Nat.add_le_add_left len _) (Nat.le_trans fits bound)

/-- Exact criterion for the physical translations and all seven stores
per record. The reverse implication only needs the first word of each
record, since the linear window and cursor are page aligned. -/
theorem descriptorAccess (h : Suitable i.config) :
    covered i.config ↔
    ∀ k, k < FrameMeta.frameCount i.config.ram → ∀ j, j < 8 → j ≠ 6 →
      let q := cell (selectedCursor i.config).tail k j
      physical (Allocation.direct q) = q ∧ Early.legal (Allocation.direct q) 8 i.config.ram = true := by
  constructor
  · exact fun ok _ hk _ hj _ => (selected i h ok).legal hk hj
  intro stores
  let a := (selectedCursor i.config).tail
  have lo : a.toNat ≤ 2^39 := i.descriptorStart h
  have page : a.toNat % 4096 = 0 := (i.descriptorValid h).aligned
  let k := (2^39 - a.toNat)/64
  change a.toNat + 64 * FrameMeta.frameCount i.config.ram ≤ 2^39
  by_cases fits : FrameMeta.frameCount i.config.ram ≤ k
  · unfold k at fits
    omega
  have access : Early.legal (Allocation.direct (cell a k 0)) 8 i.config.ram = true :=
    (stores k (Nat.lt_of_not_le fits) 0 (by decide) (by decide)).2
  have endCell : cell a k 0 = 0x8000000000 := by
    apply BitVec.eq_of_toNat_eq
    rw [cell,BitVec.toNat_add,BitVec.toNat_ofNat]
    change (a.toNat + (64 * k + 8 * 0) % 2^64) % 2^64 = 2^39
    unfold k
    omega
  rw [endCell] at access
  have no : mapped (Allocation.direct 0x8000000000) = false := by decide +kernel
  simp only [Early.legal,no,Bool.false_and] at access
  contradiction

end M0.Runtime.Input
