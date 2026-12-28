import M0.Safety.Requirements

/-! A lower bound on the advertised bank, independent of the DTB
address. When the bank ends at or below 4 GiB the bound is also
sufficient with the smallest possible reservation for the DTB.
The large-bank case is discharged separately for the linked image. -/
namespace M0.Runtime.Geometry
open MachCSL M0.Regions.Normalize DtbPlacement

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def fileGap (bytes : Nat) := RegionLayout.pageBytes bytes + 4096

/-- Minimum for the six-region path with no high pool, rounded up to
a page. The first term makes the middle free span win over the prefix.
The second includes one descriptor charge for the partial first group. -/
def leastBytes (base n bytes : Nat) : Nat :=
  let fixed := imageEnd - base + fileGap bytes
  let win := fixed + (imageStart - base + 1)
  let charge := (64 * (fixed + apBytes n) + base % 0x40000 + 62) / 63
  RegionLayout.pageBytes (max win charge)

variable {b : BootConfig} {bytes base n : Nat}

theorem gap_spec (bytes : Nat) :
    fileGap bytes % 4096 = 0 ∧ bytes + 4096 ≤ fileGap bytes ∧ fileGap bytes < bytes + 8192 := by
  unfold fileGap RegionLayout.pageBytes
  omega

theorem gap_le {k : Nat} (page : k % 4096 = 0) (len : bytes + 4096 ≤ k) : fileGap bytes ≤ k := by
  unfold fileGap RegionLayout.pageBytes
  omega

private theorem no_high (v : b.Valid) (low : b.ram.limit ≤ 2^32) : ¬ highRoom b := by
  have pos : 0 < b.ram.size := v.bank.positive
  have page : b.ram.size % 4096 = 0 := v.sizePage
  have start : b.dtbStart ≤ b.ram.limit := Nat.sub_le _ _
  unfold highRoom Pools.middleBytes Pools.lastBytes Pools.lastBase
  rw [FrameMeta.bytesFor,pageCount v]
  change ¬ _ ≤ max (b.dtbStart - 2^32) (b.ram.limit - max _ (2^32))
  omega

theorem least_iff {size : Nat} (page : size % 4096 = 0) :
    leastBytes base n bytes ≤ size ↔
      imageEnd - base + fileGap bytes + (imageStart - base + 1) ≤ size ∧
      (64 * (imageEnd - base + fileGap bytes + apBytes n) + base % 0x40000 + 62) / 63 ≤ size := by
  have round (k : Nat) : RegionLayout.pageBytes k ≤ size ↔ k ≤ size := by
    unfold RegionLayout.pageBytes
    omega
  exact (round _).trans Nat.max_le

/-- For every valid placement the remaining bank must at least pay
for the last full page following the DTB. If the high pool is empty
the metadata must come out of the same low span. -/
theorem least_necessary (v : b.Valid) (ok : Suitable b) (low : b.ram.limit ≤ 2^32) :
    leastBytes b.ram.base b.harts b.dtbBytes ≤ b.ram.size := by
  have bound := gap_le v.aligned ok.after
  have size := v.sizePage
  obtain ⟨charge,win,_⟩ := minimum_iff.mp ok.capacity
  rw [forMetadata,ite_eq_right (no_high v low)] at charge
  change (64 * (reserved b + apBytes b.harts) + b.ram.base % 0x40000 + 62) / 63 ≤ _ at charge
  unfold forSelection at win
  have le : imageEnd - b.ram.base + fileGap b.dtbBytes ≤ reserved b :=
    Nat.add_le_add_left (Nat.le_trans bound (Nat.le_max_left ..)) _
  apply (least_iff size).mpr
  constructor
  · exact Nat.le_trans (Nat.add_le_add le (Nat.le_max_left ..)) win
  · apply Nat.le_trans _ charge
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)) _) _)

theorem least_sufficient (v : b.Valid) (low : b.ram.limit ≤ 2^32)
    (before : b.ram.base < imageStart) (gap : b.dtbReserve = fileGap b.dtbBytes)
    (room : leastBytes b.ram.base b.harts b.dtbBytes ≤ b.ram.size) :
    Suitable b := by
  have align : imageStart % 4096 = 0 := by decide +kernel
  have page := v.basePage
  have after : b.dtbBytes + 4096 ≤ b.dtbReserve := by rw [gap]; exact (gap_spec _).2.1
  obtain ⟨win,charge⟩ := (least_iff v.sizePage).mp room
  have same : reserved b = imageEnd - b.ram.base + fileGap b.dtbBytes := by
    rw [reserved,Nat.sub_eq_zero_of_le low,Nat.max_zero,gap]
  refine ⟨before,after,minimum_iff.mpr ⟨?_,?_,?_⟩⟩
  · rw [forMetadata,ite_eq_right (no_high v low)]
    change (64 * (reserved b + apBytes b.harts) + b.ram.base % 0x40000 + 62) / 63 ≤ _
    rwa [same]
  · rw [forSelection,same]
    apply Nat.le_trans _ win
    apply Nat.add_le_add_left
    rw [Nat.max_le]
    refine ⟨Nat.le_refl _,?_⟩
    unfold fileGap at gap
    omega
  · have fits := v.room
    unfold BootConfig.dtbStart
    unfold RamBank.limit at low ⊢
    omega

theorem least_start (before : base < imageStart) :
    imageEnd + (imageStart - base) + 1 + fileGap bytes ≤ base + leastBytes base n bytes := by
  have image : imageStart < imageEnd := by decide +kernel
  have round (k : Nat) : k ≤ RegionLayout.pageBytes k := by
    unfold RegionLayout.pageBytes
    omega
  have need : imageEnd - base + fileGap bytes + (imageStart - base + 1) ≤
      leastBytes base n bytes := Nat.le_trans (Nat.le_max_left ..) (round _)
  omega

end M0.Runtime.Geometry
