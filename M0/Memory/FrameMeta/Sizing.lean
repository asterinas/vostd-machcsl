import M0.Memory.Regions.Geometry

/-! One 64-byte descriptor per tracked 4 KiB frame, with the final
allocation rounded up to a whole page. This calculation applies to a
single bank. OSTD rounds the lower address down to the span covered by
one page of metadata, even when that span starts before usable RAM. -/
namespace M0.FrameMeta
open MachCSL Regions.Normalize

def trackedBase (bank : RamBank) := bank.base / 0x40000 * 0x40000
def trackedStart (b : BootConfig) := BitVec.ofNat 64 (trackedBase b.ram)
def frameCount (bank : RamBank) := (bank.limit - trackedBase bank) / 4096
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
    0 < pageCount b.ram ∧ trackedBase b.ram + frameCount b.ram * 4096 = b.ram.limit ∧
    bytesFor b.ram ≤ b.ram.size ∧ frameCount b.ram * 64 + 4095 < 2^64 := by
  have hp := h.bank.positive
  have hs := h.sizePage
  have ht := h.top
  unfold RamBank.limit at ht
  have ha := h.basePage
  unfold bytesFor pageCount frameCount trackedBase RamBank.limit
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem endpoints {b : BootConfig} (h : b.Valid) :
    b.base.toNat = b.ram.base ∧ b.limit.toNat = b.ram.limit := by
  have ht := h.top
  have hb := Nat.lt_of_le_of_lt (Nat.le_add_right b.ram.base b.ram.size) ht
  simp only [BootConfig.base, BootConfig.limit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hb, and_self]

theorem spanFrames {b : BootConfig} (h : b.Valid) :
    (b.limit.toNat - (trackedStart b).toNat) / 4096 = frameCount b.ram := by
  have ht := h.top
  have hl : trackedBase b.ram < 2^64 := by
    unfold RamBank.limit at ht
    unfold trackedBase
    omega
  rw [(endpoints h).2, trackedStart, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, frameCount]

theorem trackedBounds (bank : RamBank) :
    trackedBase bank ≤ bank.base ∧ bank.base < trackedBase bank + 0x40000 ∧
    trackedBase bank % 0x40000 = 0 := by
  unfold trackedBase
  omega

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
