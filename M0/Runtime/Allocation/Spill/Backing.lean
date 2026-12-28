import M0.Runtime.Allocation.Spill.Geometry

/-! Discharge all 512 source and destination word obligations from
physical intervals. Unused bytes between the intervals are not owned. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL M0.Early M0.Runtime.View

variable {b : BootConfig} {l : Layout b} {m : Memory}

theorem backed {stop : Nat} (v : l.Valid stop) (sep : View.separated m) (src : Readable m sourcePA)
    (low : View.available m ⟨(table b).toNat,l.arena.lowLimit.toNat - (table b).toNat⟩)
    (upper : View.available m ⟨l.upper.toNat,4096 * (stop-l.cut)⟩) : Backed l m stop := by
  have base : (table b).toNat ≤ copiesStart b := v.plan.tableEnd ▸ Nat.le_add_right _ _
  have cell : TableSpace b m := by
    intro i hi
    have pos := v.plan.cell_eq (Nat.le_of_lt hi)
    have top := Nat.le_trans (v.plan.cellTop hi) v.fits
    apply hasInside low
    simp only [Interval.inside]
    omega
  have dest (j : Nat) (hj : j < stop) : Readable m (l.target j) := by
    intro k hk
    have loc := (v.page hj).dstWord (Nat.le_of_lt hk)
    have bot := v.target_lower hj
    by_cases prior : j < l.cut
    · have last := v.low_fit (j+1)
      have nextPage : l.lo (j+1) = dst b (j+1) := by rw [Layout.lo,Nat.min_eq_left prior]
      rw [nextPage,v.plan.dst_eq (v.inLoop hj),Allocation.step,
        ← v.plan.dst_eq (Nat.le_of_lt (v.inLoop hj))] at last
      rw [show dst b j = l.target j from (ite_eq_left prior).symm] at last
      apply hasInside low
      simp only [Interval.inside]
      omega
    have high : (l.target j).toNat = l.upper.toNat + 4096 * (j - l.cut) := by
      rw [Layout.target,ite_eq_right prior,v.high_eq (Nat.le_of_lt hj),Layout.upperNat]
    rw [high] at loc
    apply hasInside upper
    simp only [Interval.inside]
    omega
  exact ⟨src,cell,dest,fun j hj => wholeWord sep (dest j hj 183 (by decide))⟩

end M0.Runtime.Allocation.Spill
