import M0.Runtime.Geometry.Bounds
import M0.Runtime.Verification

/-! A valid input can still fall outside the six-region path. These
necessary conditions follow from the postcondition alone, independently
of the interpreter budget, boot index and concrete ELF. -/
namespace M0.Runtime
open MachCSL M0.Regions.Normalize Geometry

/-- The descriptor array has to fit in one contiguous allocation.
It cannot straddle the boundary between the two allocator pools. -/
def descriptorCapacity (b : BootConfig) :=
  max (min b.dtbStart (2^32) - metaStart b)
      (max (Pools.middleBytes (layoutFor b)) (Pools.lastBytes (layoutFor b)))

/-- Each page of descriptors covers 256 KiB of RAM, starting at the
previous group boundary. The AP table and copies need to fit in the
low pool before either pool can be used for descriptors. -/
def maxBankSize (b : BootConfig) :=
  if metaStart b ≤ min b.dtbStart (2^32) then
    64 * descriptorCapacity b - b.ram.base % 0x40000
  else 0

private theorem capacityAligned {b : BootConfig} (v : (layoutFor b).Valid) :
    descriptorCapacity b % 4096 = 0 := by
  have start : metaStart b % 4096 = 0 := by
    have hk := v.kernelPage
    unfold metaStart copyStart copiesStart Processors.Request.bytesFor
    rw [template.2]
    omega
  have dt : b.dtbStart % 4096 = 0 := v.dtbPage
  have low : (min b.dtbStart (2^32) - metaStart b) % 4096 = 0 := by omega
  have first : Pools.middleBytes (layoutFor b) % 4096 = 0 := by
    change (b.dtbStart - 2^32) % 4096 = 0
    omega
  have last : Pools.lastBytes (layoutFor b) % 4096 = 0 := by
    have top := v.topPage
    have finish := v.blobPage
    unfold Pools.lastBytes Pools.lastBase
    omega
  have alignedMax {x y : Nat} (a : x % 4096 = 0) (b : y % 4096 = 0) : max x y % 4096 = 0 := by
    rcases Nat.le_total x y with h|h
    · rwa [Nat.max_eq_right h]
    rwa [Nat.max_eq_left h]
  exact alignedMax low (alignedMax first last)

theorem room_iff_maxBankSize {b : BootConfig} (hb : b.Valid) (v : (layoutFor b).Valid) :
    room b ↔ b.ram.size ≤ maxBankSize b := by
  have positive := hb.bank.positive
  unfold maxBankSize
  split
  · rename_i fits
    have enough : room b ↔ FrameMeta.bytesFor b.ram ≤ descriptorCapacity b := by
      unfold room lowRoom highRoom descriptorCapacity
      omega
    rw [enough,FrameMeta.bytesFor,pageCount hb]
    have aligned := capacityAligned v
    generalize descriptorCapacity b = cap at aligned ⊢
    omega
  rename_i outside
  exact ⟨fun h => False.elim (outside h.1),fun h => False.elim (Nat.not_le_of_gt positive h)⟩

theorem Report.necessary {b : BootConfig} {s : Early.State} (h : Report b s)
    (hb : b.Valid) :
    b.ram.base < imageStart ∧ b.dtbBytes + 4096 ≤ b.dtbReserve ∧
      forMetadata b ≤ b.ram.size := by
  have before : b.ram.base < imageStart := h.layout.before
  refine ⟨before,?_,(room_iff hb before).mp h.capacity⟩
  have tail : b.dtbStart + RegionLayout.pageBytes b.dtbBytes < b.ram.limit :=
    h.layout.after
  have ha := hb.aligned
  unfold BootConfig.dtbStart RegionLayout.pageBytes at tail
  omega

namespace Input
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem requiredSpace {img : Image} {budget n count : Nat}
    (h : i.checkBoot k img budget = some (n,count)) :
    i.config.ram.base < imageStart ∧ dt.size + 4096 ≤ i.config.dtbReserve ∧
      forMetadata i.config ≤ i.config.ram.size := by
  obtain ⟨_,_,_,_,_,report,_⟩ := i.checkBoot_sound k h
  exact report.necessary i.supported.valid

theorem noReport (obstacle : i.config.dtbReserve < dt.size + 4096 ∨
    i.config.ram.size < forMetadata i.config) (img : Image) (budget : Nat) :
    i.checkBoot k img budget = none := by
  cases he : i.checkBoot k img budget with
  | none => rfl
  | some res =>
    obtain ⟨n,c⟩ := res
    obtain ⟨_,tail,minSize⟩ := i.requiredSpace k he
    rcases obstacle with short|small
    · exact False.elim (Nat.not_le_of_gt short tail)
    exact False.elim (Nat.not_le_of_gt small minSize)

/-- No replay budget can compensate for insufficient contiguous space.
The preliminary metadata cost increases with RAM even above 4 GiB. -/
theorem noReportAboveLimit (obstacle : maxBankSize i.config < i.config.ram.size)
    (img : Image) (budget : Nat) : i.checkBoot k img budget = none := by
  cases he : i.checkBoot k img budget with
  | none => rfl
  | some res =>
    obtain ⟨n,c⟩ := res
    obtain ⟨_,_,_,_,_,report,_⟩ := i.checkBoot_sound k he
    have enough := (room_iff_maxBankSize i.supported.valid report.layout).mp report.capacity
    exact False.elim (Nat.not_le_of_gt obstacle enough)

end Input
end M0.Runtime
