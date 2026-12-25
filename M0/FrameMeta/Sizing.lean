import M0.Regions.Geometry

/-! One 64-byte descriptor per tracked 4 KiB frame, with the final
allocation rounded up to a whole page. This calculation applies to a
single bank when the scan returns the bank endpoints without widening. -/
namespace M0.FrameMeta
open MachCSL Regions.Normalize

def frameCount (bank : RamBank) := bank.size / 4096
def pageCount (bank : RamBank) := (frameCount bank * 64 + 4095) / 4096
def bytesFor (bank : RamBank) := pageCount bank * 4096

theorem pageCount_spec (bank : RamBank) :
    frameCount bank * 64 ≤ bytesFor bank ∧
      ∀ n : Nat, frameCount bank * 64 ≤ n * 4096 → pageCount bank ≤ n := by
  unfold bytesFor pageCount
  constructor
  · omega
  · intro n hn
    omega

theorem countBounds {b : BootConfig} (h : b.Valid) :
    0 < pageCount b.ram ∧ frameCount b.ram * 4096 = b.ram.size ∧
    bytesFor b.ram ≤ b.ram.size ∧ frameCount b.ram * 64 + 4095 < 2^64 := by
  have hp := h.bank.positive
  have hs := h.sizePage
  have ht := h.top
  unfold RamBank.limit at ht
  unfold bytesFor pageCount frameCount
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem endpoints {b : BootConfig} (h : b.Valid) :
    b.base.toNat = b.ram.base ∧ b.limit.toNat = b.ram.limit := by
  have ht := h.top
  have hb := Nat.lt_of_le_of_lt (Nat.le_add_right b.ram.base b.ram.size) ht
  simp only [BootConfig.base, BootConfig.limit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hb, and_self]

theorem spanFrames {b : BootConfig} (h : b.Valid) :
    (b.limit.toNat - b.base.toNat) / 4096 = frameCount b.ram := by
  rw [(endpoints h).1, (endpoints h).2, RamBank.limit, Nat.add_sub_cancel_left, frameCount]

/-- The boot allocator may use the middle interval only if the rounded
request actually fits. This is independent of the largest-region test. -/
def fitsGap (l : RegionLayout) := l.kernelEnd + bytesFor l.ram ≤ l.dtbStart

instance (l : RegionLayout) : Decidable (fitsGap l) := by unfold fitsGap; infer_instance

theorem fitsGap.inside {l : RegionLayout} (h : fitsGap l) (hv : l.Valid) :
    l.ram.contains l.main.start (bytesFor l.ram) ∧
      l.main.start.toNat + bytesFor l.ram ≤ l.dtbStart := by
  have hl := hv.before
  have hk := hv.kernel
  have hb := hv.blob
  have he := hv.after
  unfold fitsGap at h
  rw [RamBank.contains,hv.mainSize.1]
  exact ⟨⟨by omega,by omega⟩,h⟩

end M0.FrameMeta
