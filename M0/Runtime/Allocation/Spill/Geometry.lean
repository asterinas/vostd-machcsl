import M0.Runtime.Allocation.Spill.Spec

/-! Derive the pool switch, copy geometry and both cursors solely from
the remaining capacity. A partial last low page is never allocated. -/
namespace M0.Runtime.Allocation.Spill.Layout
open MachCSL M0.Runtime.Pools

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

variable {b : BootConfig} {l : Layout b} {i j : Nat}

theorem lo_zero (l : Layout b) : l.lo 0 = dst b 0 := by simp [lo]

theorem hi_zero (l : Layout b) : l.hi 0 = l.upper := by
  simp [hi,upperNat]

namespace Valid
variable {stop : Nat} (v : l.Valid stop)
include v

theorem inLoop (more : j < stop) : j < b.harts - 1 :=
  Nat.lt_of_lt_of_le more v.bounded

theorem tableMapped : copiesStart b ≤ linearLimit :=
  Nat.le_trans v.plan.table_low (by decide)

theorem cut_lt : l.cut < b.harts - 1 := by
  have short := v.short
  have fit := v.fits
  unfold metaStart copyStart at short
  rw [template.2] at short
  unfold cut
  omega

theorem multi : 1 < b.harts := by
  have := v.cut_lt
  omega

theorem tableRequest : Request l.arena (table b) (tableSize b) := by
  have old := Request.tableRequest v.plan v.multi
  refine ⟨old.low,old.aligned,old.positive,old.pages,?_⟩
  rw [v.plan.bytes_eq,v.plan.tableEnd]
  exact v.fits

theorem low_eq (j : Nat) :
    (l.lo j).toNat = copiesStart b + 4096 * min j l.cut := by
  have := v.cut_lt
  rw [lo,v.plan.dst_eq (by omega),copyStart,template.2,Nat.mul_comm]

theorem low_fit (j : Nat) : (l.lo j).toNat ≤ l.arena.lowLimit.toNat := by
  rw [v.low_eq]
  have := v.fits
  unfold cut
  omega

theorem hi_le (hj : j ≤ stop) :
    l.upperNat j ≤ l.arena.highLimit.toNat ∧ l.upperNat j ≤ linearLimit := by
  have cap := v.capacity
  have lin := v.mapped
  unfold upperNat at *
  omega

theorem high_eq (hj : j ≤ stop) : (l.hi j).toNat = l.upperNat j :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (v.hi_le hj).1 l.arena.highLimit.isLt)

theorem high_lower (hj : j ≤ stop) : 2^32 ≤ (l.hi j).toNat := by
  rw [v.high_eq hj]
  exact Nat.le_trans (Nat.le_trans v.split v.start) (Nat.le_add_right _ _)

theorem high_aligned (hj : j ≤ stop) : (l.hi j).toNat % 4096 = 0 := by
  rw [v.high_eq hj,upperNat]
  have := v.aligned
  omega

theorem high_next (more : j < stop) (after : l.cut ≤ j) :
    (l.hi j).toNat + 4096 = (l.hi (j+1)).toNat := by
  rw [v.high_eq (Nat.le_of_lt more),v.high_eq more]
  unfold upperNat
  omega

theorem table_before : copiesStart b ≤ 2^32 :=
  Nat.le_trans v.fits l.arena.below

theorem target_lower (more : j < stop) :
    copiesStart b ≤ (l.target j).toNat := by
  unfold target
  split
  · exact v.plan.dstLow (Nat.le_of_lt (v.inLoop more))
  exact Nat.le_trans v.table_before (v.high_lower (Nat.le_of_lt more))

theorem page (more : j < stop) : Page b (l.target j) := by
  unfold target
  split
  · rename_i before
    have last := v.low_fit (j+1)
    have atNext : l.lo (j+1) = dst b (j+1) := by rw [lo,Nat.min_eq_left before]
    have hj := v.inLoop more
    rw [atNext,v.plan.dst_eq hj,Allocation.step,← v.plan.dst_eq (Nat.le_of_lt hj)] at last
    refine ⟨?_,?_,Nat.le_trans (Nat.le_trans last l.arena.below) (by decide),?_⟩
    · rw [v.plan.base,v.plan.dst_eq (Nat.le_of_lt hj)]
      exact Nat.le_trans (Nat.le_add_right _ _) (v.plan.copyBound (Nat.le_of_lt hj)).1
    · rw [v.plan.dst_eq (Nat.le_of_lt hj),← Allocation.step]
      exact Nat.le_trans (v.plan.copyBound hj).2.2.1 (Nat.le_of_lt v.plan.top.1)
    rw [v.plan.dst_eq (Nat.le_of_lt hj),v.plan.dst_aligned]
  rename_i after
  have low := v.high_lower (Nat.le_of_lt more)
  have table : (table b).toNat ≤ copiesStart b := v.plan.tableEnd ▸ Nat.le_add_right _ _
  refine ⟨Nat.le_trans table (Nat.le_trans v.table_before low),?_,?_,
    v.high_aligned (Nat.le_of_lt more)⟩
  · rw [v.high_next more (Nat.le_of_not_lt after),v.high_eq more]
    exact Nat.le_trans (v.hi_le more).1 v.accessible
  rw [v.high_next more (Nat.le_of_not_lt after),v.high_eq more]
  exact (v.hi_le more).2

theorem separated (prior : i < j) (more : j < stop) :
    (l.target i).toNat + 4096 ≤ (l.target j).toNat := by
  have bound := v.inLoop more
  unfold target
  by_cases before : j < l.cut
  · rw [ite_eq_left before,ite_eq_left (Nat.lt_trans prior before)]
    exact (v.plan.separation prior (v.inLoop more)).2.2.1
  rw [ite_eq_right before]
  by_cases low : i < l.cut
  · rw [ite_eq_left low]
    have previously : l.lo (i+1) = dst b (i+1) := by rw [lo,Nat.min_eq_left low]
    have old := v.low_fit (i+1)
    rw [previously,v.plan.dst_eq (by omega),step,← v.plan.dst_eq (j := i) (by omega)] at old
    exact Nat.le_trans (Nat.le_trans old l.arena.below) (v.high_lower (Nat.le_of_lt more))
  rw [ite_eq_right low,v.high_eq (by omega),v.high_eq (Nat.le_of_lt more)]
  unfold upperNat
  omega

theorem step (more : j < stop) :
    (Cursors.ofTails l.arena (l.lo j) (l.hi j)).step 4096 =
      (some (l.target j),Cursors.ofTails l.arena (l.lo (j+1)) (l.hi (j+1))) := by
  have bound := v.inLoop more
  by_cases low : j < l.cut
  · have fits := v.low_fit (j+1)
    have prev : l.lo j = dst b j := by rw [lo,Nat.min_eq_left (Nat.le_of_lt low)]
    have updated : l.lo (j+1) = dst b (j+1) := by rw [lo,Nat.min_eq_left low]
    have keep : l.hi (j+1) = l.hi j := by
      unfold hi upperNat
      rw [Nat.sub_eq_zero_of_le low,Nat.sub_eq_zero_of_le (Nat.le_of_lt low)]
    rw [updated,v.plan.dst_eq bound,Allocation.step,← v.plan.dst_eq (Nat.le_of_lt bound)] at fits
    rw [target,ite_eq_left low,prev,updated,keep,Cursors.stepLow fits]
    simp only [Cursors.ofTails,Allocator.Cursor.advance,← v.plan.advancePage bound]
    rfl
  have no : l.arena.lowLimit.toNat < (l.lo j).toNat + 4096 := by
    rw [v.low_eq,Nat.min_eq_right (Nat.le_of_not_lt low)]
    unfold cut
    omega
  have fits : (l.hi j).toNat + 4096 ≤ l.arena.highLimit.toNat := by
    rw [v.high_next more (Nat.le_of_not_lt low),v.high_eq more]
    exact (v.hi_le more).1
  have keep : l.lo (j+1) = l.lo j := by
    rw [lo,lo,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
  have updated : l.hi j + 4096 = l.hi (j+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    change ((l.hi j).toNat + 4096) % 2^64 = _
    rw [v.high_next more (Nat.le_of_not_lt low),Nat.mod_eq_of_lt (l.hi (j+1)).isLt]
  rw [target,ite_eq_right low,keep,Cursors.stepHigh no fits]
  simp only [Cursors.ofTails,Allocator.Cursor.advance,← updated]
  rfl

end Valid
end M0.Runtime.Allocation.Spill.Layout
