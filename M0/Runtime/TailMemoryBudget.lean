import M0.Runtime.TailMemoryBase
import M0.Runtime.Budget

/-! The AP storage interval in the execution proof coincides with the
pointer table followed by the page-rounded CPU-local copies. Its upper
endpoint is the beginning of the separately budgeted frame descriptors. -/

namespace M0.Runtime.Input
open MachCSL M0.Regions.Normalize

namespace Tail

theorem apStart (b : BootConfig) : apPA.toNat = (layoutFor b).kernelEnd := by
  change apPA.toNat = KA.linked.physBase.toNat +
    RegionLayout.pageBytes (KA.bssEnd - KA.kernelBase).toNat
  decide +kernel

theorem apEnd (b : BootConfig) : apPA.toNat + apSize b = metaStart b := by
  rw [apStart]
  unfold apSize metaStart copyStart copiesStart localBytes
  exact (Nat.add_assoc _ _ _).symm

end Tail

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem tailFitsBefore {img : Image} (layout : Tail.layout img = true)
    (fits : img.fits i.config = true) (capacity : metaStart i.config ≤ i.config.dtbStart) :
    i.tailOK img = true := by
  have low : i.config.kernelFloor ≤ Tail.deepPA.toNat := by
    have deep : img.dataLayout Tail.deepPA Tail.deepSize true = true := by
      simp only [Tail.layout, Bool.and_eq_true] at layout
      grind only
    simp only [Image.dataLayout, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at deep
    obtain ⟨s, hs, ⟨_, ha⟩, _⟩ := deep
    simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at fits
    exact Nat.le_trans (fits s hs).1 ha
  have high : Tail.apPA.toNat + Tail.apSize i.config ≤ pa.toNat := by
    have hd : pa.toNat = i.config.dtbStart :=
      (congrArg BitVec.toNat i.address.symm).trans i.supported.valid.dtb_toNat
    rw [Tail.apEnd, hd]
    exact capacity
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨layout, low⟩, high⟩

theorem tailFits {img : Image} (layout : Tail.layout img = true)
    (fits : img.fits i.config = true) (capacity : room i.config) :
    i.tailOK img = true :=
  i.tailFitsBefore layout fits capacity.dtb

end M0.Runtime.Input
