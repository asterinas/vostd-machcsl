import M0.Runtime.Geometry.Allocation

/-! Ownership after the single descriptor request. The chosen pool
advances by the descriptor size. The other pool is still available
from its original cursor. Both facts refer to the same residual image. -/

namespace M0.Runtime
open MachCSL Iris Iris.BI Iris.ProofMode M0.Allocator M0.Regions.Normalize Geometry

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def remainingLow (b : BootConfig) : Cursor :=
  let c := descriptorCursor b
  if lowRoom b then c.advance c.tail (FrameMeta.bytesFor b.ram) else c

def remainingHigh (b : BootConfig) : Cursor :=
  let c := highCursor b
  if lowRoom b then c else c.advance c.tail (FrameMeta.bytesFor b.ram)

namespace Input

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem lowValid (h : Suitable i.config) :
    Cursor.Valid i.afterDescriptors (remainingLow i.config) machine.ram := by
  by_cases low : lowRoom i.config
  · simpa only [afterDescriptors, remainingLow, selectedCursor, ite_eq_left low] using
      (i.descriptorResidual h).2.2.1
  have before := i.lowBefore h
  have bound : (descriptorCursor i.config).limit.toNat ≤
      (highCursor i.config).tail.toNat :=
    Nat.le_trans (Nat.le_of_eq (Pools.lowEnd_eq _))
      (Nat.le_trans (Nat.min_le_right ..) (i.fallback h low).1)
  simp only [afterDescriptors, remainingLow, selectedCursor, ite_eq_right low]
  refine { before with free := ?_ }
  exact fun p lo hi => ⟨before.free p lo hi, Or.inl (Nat.lt_of_lt_of_le hi bound)⟩

theorem highValid (h : Suitable i.config) (above : 2^32 < i.config.ram.limit) :
    Cursor.Valid i.afterDescriptors (remainingHigh i.config) machine.ram := by
  by_cases low : lowRoom i.config
  · have before := i.highBefore h above
    have bound : (descriptorCursor i.config).tail.toNat + FrameMeta.bytesFor i.config.ram ≤
        (highCursor i.config).tail.toNat := by
      rcases (Pools.range (i.validLayout h) h.prefer).1 with empty | active
      · exact absurd empty.2.2 (Nat.not_le_of_gt above)
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le ..) _) (Nat.le_trans low.low active.1)
    simp only [afterDescriptors, remainingHigh, selectedCursor, ite_eq_left low]
    refine { before with free := ?_ }
    exact fun p lo hi => ⟨before.free p lo hi, Or.inr (Nat.le_trans bound lo)⟩
  simpa only [afterDescriptors, remainingHigh, selectedCursor, ite_eq_right low] using
    (i.descriptorResidual h).2.2.1

private theorem highActive (h : Suitable i.config) {a : PAddr} {n : Nat}
    (fits : (remainingHigh i.config).Fits a n) : 2^32 < i.config.ram.limit := by
  rcases (Pools.range (i.validLayout h) h.prefer).1 with empty | active
  · have bound := fits.2.2.2.2
    have limit : (remainingHigh i.config).limit = 0 := by
      unfold remainingHigh
      split <;> exact empty.2.1
    rw [limit] at bound
    have pos := fits.2.2.1
    simp at bound
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt active.1 active.2.2.1) active.2.2.2.1

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem takeNext (h : Suitable i.config) {c : Cursor}
    (v : Cursor.Valid i.afterDescriptors c machine.ram)
    {a : PAddr} {n : Nat} (fits : c.Fits a n) (real : BootImage) :
    let d := (selectedCursor i.config).tail
    real.pool (i.tailPool.takeRows program.rows).free ⊢@{IProp GF}
      Early.block d (FrameMeta.bytesFor i.config.ram) (fun j => real.byte (d.toNat + j)) ∗
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗
      real.pool (i.afterDescriptors.takeRange a n).free := by
  have take : real.pool i.afterDescriptors.free ⊢@{IProp GF}
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗
      real.pool (i.afterDescriptors.takeRange a n).free := by
    refine real.pool_bytes curCtx a _ n (v.inside fits) ?_ (v.available fits) (fun _ hp => hp)
    intro j hj
    rw [(BootImage.ram_offset (v.inside fits) j hj).2]
  have desc := i.takeDescriptors (GF := GF) h real
  dsimp only at desc ⊢
  unfold afterDescriptors at take ⊢
  iintro H
  icases desc $$ H with ⟨Hd, H⟩
  iframe Hd
  iapply take $$ H

/-- A second request may use a page in the untouched low pool or a
page after the descriptors in the same low pool. -/
theorem takeRemainingLow (h : Suitable i.config)
    {a : PAddr} {n : Nat} (fits : (remainingLow i.config).Fits a n) (real : BootImage) :
    let d := (selectedCursor i.config).tail
    real.pool (i.tailPool.takeRows program.rows).free ⊢@{IProp GF}
      Early.block d (FrameMeta.bytesFor i.config.ram) (fun j => real.byte (d.toNat + j)) ∗
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗
      real.pool (i.afterDescriptors.takeRange a n).free :=
  i.takeNext h (i.lowValid h) fits real

/-- In the high fallback case the next request must start past the
whole descriptor array. A fitting request also rules out the empty pool. -/
theorem takeRemainingHigh (h : Suitable i.config)
    {a : PAddr} {n : Nat} (fits : (remainingHigh i.config).Fits a n) (real : BootImage) :
    let d := (selectedCursor i.config).tail
    real.pool (i.tailPool.takeRows program.rows).free ⊢@{IProp GF}
      Early.block d (FrameMeta.bytesFor i.config.ram) (fun j => real.byte (d.toNat + j)) ∗
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗
      real.pool (i.afterDescriptors.takeRange a n).free :=
  i.takeNext h (i.highValid h (i.highActive h fits)) fits real

/-- A successful low reservation leaves the full high interval free. -/
theorem takeHigh (h : Suitable i.config) (low : lowRoom i.config)
    {a : PAddr} {n : Nat} (fits : (highCursor i.config).Fits a n) (real : BootImage) :
    let d := (descriptorCursor i.config).tail
    real.pool (i.tailPool.takeRows program.rows).free ⊢@{IProp GF}
      Early.block d (FrameMeta.bytesFor i.config.ram) (fun j => real.byte (d.toNat + j)) ∗
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗
      real.pool (i.afterDescriptors.takeRange a n).free := by
  have ok : (remainingHigh i.config).Fits a n := by
    simpa only [remainingHigh, ite_eq_left low] using fits
  simpa only [selectedCursor, ite_eq_left low] using i.takeRemainingHigh (GF := GF) h ok real

end Input
end M0.Runtime
