import M0.Runtime.Geometry.Bounds
import M0.Runtime.Verification

/-! A valid input can still fall outside the six-region path. These
necessary conditions follow from the postcondition alone, independently
of the interpreter budget, boot index and concrete ELF. -/
namespace M0.Runtime
open MachCSL M0.Regions.Normalize Geometry

/-- At a fixed DTB address and hart count the remaining low pages
bound the *entire* RAM bank. Each page describes 256 KiB, including
the part of the first tracked group below the start of RAM. -/
def maxBankSize (b : BootConfig) :=
  64 * (min b.dtbStart (2^32) - metaStart b) - b.ram.base % 0x40000

theorem room_iff_maxBankSize {b : BootConfig} (hb : b.Valid) (v : (layoutFor b).Valid) :
    room b ↔ b.ram.size ≤ maxBankSize b := by
  have positive := hb.bank.positive
  have start : metaStart b % 4096 = 0 := by
    have hk := v.kernelPage
    unfold metaStart copyStart copiesStart Processors.Request.bytesFor
    rw [template.2]
    omega
  have stop : min b.dtbStart (2^32) % 4096 = 0 := by
    have dt : b.dtbStart % 4096 = 0 := v.dtbPage
    omega
  rw [room,FrameMeta.bytesFor,pageCount hb,maxBankSize]
  generalize min b.dtbStart (2^32) = limit at stop ⊢
  omega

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

/-- No replay budget can compensate for an insufficient low pool.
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
