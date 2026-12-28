import M0.Runtime.TailMemoryBudget
import M0.Runtime.Pools

/-! Geometry of the early AP allocation. The pointer table consumes a
page-rounded prefix. Each following allocation consumes exactly one page.
All interval arithmetic is over natural numbers, with separate facts for
the physical addresses represented by the machine. -/

namespace M0.Runtime.Allocation
open MachCSL M0.Regions.Normalize M0.Allocator M0.Processors

set_option maxHeartbeats 2000000

/-- Shared setup for the CPU-local initialization. With spilling enabled
only the pointer table must fit below 4 GiB. The ordinary low-only path
retains the stronger room condition used by the frame metadata proof. -/
abbrev planCapacity (b : BootConfig) : Bool → Prop
  | false => room b
  | true => copiesStart b ≤ 2^32 ∧ metaStart b ≤ b.dtbStart

structure Plan (b : BootConfig) (spill : Bool := false) : Prop where
  valid : b.Valid
  layout : (layoutFor b).Valid
  capacity : planCapacity b spill
  count : b.harts < 2^32

theorem fromInput {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (layout : (layoutFor i.config).Valid) (capacity : room i.config) :
    Plan i.config := ⟨i.supported.valid, layout, capacity, i.count.2⟩

theorem fromInputSpill {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (layout : (layoutFor i.config).Valid)
    (tableLow : copiesStart i.config ≤ 2^32) (beforeDtb : metaStart i.config ≤ i.config.dtbStart) :
    Plan i.config true := ⟨i.supported.valid,layout,⟨tableLow,beforeDtb⟩,i.count.2⟩

def table (b : BootConfig) := (layoutFor b).main.start
def slot (b : BootConfig) (j : Nat) := table b + BitVec.ofNat 64 (8 * j)
def dst (b : BootConfig) (j : Nat) := BitVec.ofNat 64 (copyStart b j)
/-- The machine allocator advances only its low pointer. The free-memory
resource may extend further, up to the DTB. -/
def lowInitial (b : BootConfig) : Cursor := ⟨table b, Pools.lowEnd (layoutFor b)⟩
def cursor (b : BootConfig) (j : Nat) : Cursor := ⟨dst b j, Pools.lowEnd (layoutFor b)⟩

variable {b : BootConfig} {j k : Nat}

theorem step (b : BootConfig) (j : Nat) : copyStart b (j + 1) = copyStart b j + 4096 := by
  unfold copyStart
  rw [template.2]
  omega

theorem pages {j k : Nat} (h : j ≤ k) : copyStart b j ≤ copyStart b k := by
  unfold copyStart
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

namespace Plan

theorem end_low (p : Plan b) : metaStart b ≤ (Pools.lowEnd (layoutFor b)).toNat := by
  rw [Pools.lowEnd_eq]
  exact p.capacity.1

section
variable {spill : Bool} (p : Plan b spill)
include p

theorem base : (table b).toNat = (layoutFor b).kernelEnd := p.layout.mainSize.1

theorem table_eq : table b = Input.Tail.apPA :=
  BitVec.eq_of_toNat_eq (p.base.trans (Input.Tail.apStart b).symm)

theorem bottom : b.ram.base < (table b).toNat := by
  rw [p.base]
  exact Nat.lt_trans p.layout.before p.layout.kernel

theorem top : b.dtbStart < b.ram.limit ∧ b.ram.limit < 2^64 :=
  ⟨Nat.lt_trans p.layout.blob p.layout.after, p.valid.top⟩

theorem end_le : metaStart b ≤ b.dtbStart := by
  cases spill
  · exact room.dtb p.capacity
  exact p.capacity.2

theorem table_low : copiesStart b ≤ 2^32 := by
  cases spill
  · exact Nat.le_trans (Nat.le_add_right _ _) (room.low p.capacity)
  exact p.capacity.1

theorem spillPlan : Plan b true :=
  ⟨p.valid,p.layout,⟨p.table_low,p.end_le⟩,p.count⟩

theorem tableBound : 8 * (b.harts - 1) ≤ Request.bytesFor b.harts ∧
    Request.bytesFor b.harts ≤ 2^35 ∧ Request.bytesFor b.harts % 4096 = 0 := by
  have := p.count
  unfold Request.bytesFor
  omega

theorem copyBound (hj : j ≤ b.harts - 1) :
    copiesStart b ≤ copyStart b j ∧ copyStart b j ≤ metaStart b ∧
    copyStart b j ≤ b.dtbStart ∧ copyStart b j < 2^64 := by
  have h : copyStart b j ≤ metaStart b := pages hj
  have e := p.end_le
  have top := p.top
  exact ⟨Nat.le_add_right _ _, h, by omega, by omega⟩

theorem dst_eq (hj : j ≤ b.harts - 1) : (dst b j).toNat = copyStart b j :=
  Nat.mod_eq_of_lt (p.copyBound hj).2.2.2

theorem dst_aligned (j : Nat) : copyStart b j % 4096 = 0 := by
  have h := p.layout.kernelPage
  have a := p.tableBound.2.2
  unfold copyStart copiesStart
  rw [template.2]
  omega

theorem slot_eq (hj : j ≤ b.harts - 1) : (slot b j).toNat = (table b).toNat + 8 * j := by
  have h := (p.copyBound (j := 0) (Nat.zero_le _)).2.2.2
  have bound := p.tableBound.1
  simp only [copyStart, copiesStart, Nat.zero_mul, Nat.add_zero, ← p.base] at h
  rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem slot_end (hj : j < b.harts - 1) : (slot b j).toNat + 8 ≤ copiesStart b := by
  rw [p.slot_eq (Nat.le_of_lt hj), p.base, copiesStart]
  have := p.tableBound.1
  omega

theorem separation (hj : j < k) (hk : k < b.harts - 1) :
    (slot b j).toNat + 8 ≤ (slot b k).toNat ∧
    (slot b k).toNat + 8 ≤ (dst b j).toNat ∧
    (dst b j).toNat + 4096 ≤ (dst b k).toNat ∧
    (dst b k).toNat + 4096 ≤ metaStart b := by
  have h := Nat.le_of_lt (Nat.lt_trans hj hk)
  have l := Nat.le_of_lt hk
  rw [p.dst_eq h, p.dst_eq l, ← step, ← step]
  refine ⟨?_, Nat.le_trans (p.slot_end hk) (p.copyBound h).1, pages hj, pages hk⟩
  rw [p.slot_eq h, p.slot_eq l]
  omega

end

section
variable (p : Plan b)
include p

theorem nextFits (hj : j < b.harts - 1) : (cursor b j).Fits (dst b j) 4096 := by
  refine ⟨Nat.le_refl _, ?_, by decide, by decide, ?_⟩
  · rw [p.dst_eq (Nat.le_of_lt hj), p.dst_aligned]
  change (dst b j).toNat + 4096 ≤ (Pools.lowEnd (layoutFor b)).toNat
  rw [p.dst_eq (Nat.le_of_lt hj), ← step]
  exact Nat.le_trans (p.copyBound hj).2.1 p.end_low

theorem nextCursor (hj : j < b.harts - 1) :
    (cursor b j).advance (dst b j) 4096 = cursor b (j + 1) := by
  have ht := (p.nextFits hj).noWrap
  rw [p.dst_eq (Nat.le_of_lt hj), ← step, ← p.dst_eq hj] at ht
  exact congrArg (fun a => Cursor.mk a (Pools.lowEnd (layoutFor b))) (BitVec.eq_of_toNat_eq ht)

end

variable {spill : Bool} (p : Plan b spill)
include p

theorem tableFits (lo : 1 < b.harts) :
    (lowInitial b).Fits (table b) (Request.bytesFor b.harts) := by
  refine ⟨Nat.le_refl _, p.base.symm ▸ p.layout.kernelPage,
    (Request.bounds lo (Nat.le_of_lt p.count)).1, p.tableBound.2.2, ?_⟩
  change (table b).toNat + Request.bytesFor b.harts ≤ (Pools.lowEnd (layoutFor b)).toNat
  rw [p.base]
  rw [Pools.lowEnd_eq]
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) p.end_le,p.table_low⟩

theorem firstCursor (lo : 1 < b.harts) :
    (lowInitial b).advance (table b) (Request.bytesFor b.harts) = cursor b 0 := by
  have ht := (p.tableFits lo).noWrap
  rw [p.base, show (layoutFor b).kernelEnd + Request.bytesFor b.harts = copyStart b 0 by
    simp [copyStart, copiesStart], ← p.dst_eq (Nat.zero_le _)] at ht
  exact congrArg (fun a => Cursor.mk a (Pools.lowEnd (layoutFor b))) (BitVec.eq_of_toNat_eq ht)

theorem skipCursor (one : b.harts = 1) : lowInitial b = cursor b 0 := by
  have ht : table b = dst b 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [p.base, p.dst_eq (Nat.zero_le _)]
    simp [copyStart, copiesStart, Request.bytesFor, one]
  exact congrArg (fun a => Cursor.mk a (Pools.lowEnd (layoutFor b))) ht

end Plan
end M0.Runtime.Allocation
