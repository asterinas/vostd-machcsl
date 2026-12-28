import M0.Runtime.Allocation.Spill.Link
import M0.Runtime.Allocation.Before

/-! The selected high interval can begin at the exclusive end of
the low pool. In this case each destination still follows the previous
one in physical memory, although early_alloc advances a different
cursor after the split. -/

namespace M0.Runtime.Allocation.Spill
open MachCSL M0.Early M0.Regions.Normalize M0.Runtime.Pools

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

def boot (b : BootConfig) : Layout b := ⟨.ofBoot b, highStart (layoutFor b)⟩

variable {b : BootConfig} {m : Memory}

/-- The high portion of the main usable row wins ties with the
trailing row. The selected intervals meet at exactly 4 GiB. -/
theorem bootBounds (p : Plan b true) (cross : 2^32 < metaStart b)
    (first : lastBytes (layoutFor b) ≤ middleBytes (layoutFor b)) :
    (boot b).arena.lowLimit.toNat = 2^32 ∧ (boot b).upper.toNat = 2^32 ∧
      (boot b).arena.highLimit.toNat = b.dtbStart := by
  have split : 2^32 < (layoutFor b).dtbStart := Nat.lt_of_lt_of_le cross p.end_le
  change (lowEnd (layoutFor b)).toNat = 2^32 ∧ (highStart (layoutFor b)).toNat = 2^32 ∧
    (highEnd (layoutFor b)).toNat = b.dtbStart
  rw [lowEnd_eq,Nat.min_eq_right (Nat.le_of_lt split),highStart,highEnd,
    ite_eq_right (Nat.not_lt_of_ge first),ite_eq_right (Nat.not_lt_of_ge first),
    ite_eq_left split,ite_eq_left split]
  exact ⟨rfl,rfl,Nat.mod_eq_of_lt (Nat.lt_trans p.top.1 p.top.2)⟩

theorem bootCut (p : Plan b true) (cross : 2^32 < metaStart b) :
    copiesStart b + 4096 * (boot b).cut = 2^32 ∧ (boot b).cut < b.harts-1 := by
  have split : 2^32 ≤ (layoutFor b).dtbStart := Nat.le_trans (Nat.le_of_lt cross) p.end_le
  have page : copiesStart b % 4096 = 0 := by
    simpa only [copyStart,Nat.zero_mul,Nat.add_zero] using p.dst_aligned 0
  have fit := p.table_low
  have endLow : (boot b).arena.lowLimit.toNat = 2^32 :=
    (lowEnd_eq _).trans (Nat.min_eq_right split)
  unfold Layout.cut
  rw [endLow]
  unfold metaStart copyStart at cross
  rw [template.2] at cross
  omega

theorem bootUpper (p : Plan b true) (cross : 2^32 < metaStart b)
    (first : lastBytes (layoutFor b) ≤ middleBytes (layoutFor b))
    {j : Nat} (after : (boot b).cut ≤ j) :
    (boot b).upperNat j = copyStart b j := by
  have cut := (bootCut p cross).1
  rw [Layout.upperNat,(bootBounds p cross first).2.1,copyStart,template.2]
  omega

theorem bootTarget (p : Plan b true) (cross : 2^32 < metaStart b)
    (first : lastBytes (layoutFor b) ≤ middleBytes (layoutFor b)) (j : Nat) :
    (boot b).target j = dst b j := by
  rw [Layout.target]
  split
  · rfl
  rename_i after
  rw [Layout.hi,bootUpper p cross first (Nat.le_of_not_lt after)]
  rfl

theorem bootValid (p : Plan b true) (cross : 2^32 < metaStart b)
    (mapped : metaStart b ≤ linearLimit)
    (first : lastBytes (layoutFor b) ≤ middleBytes (layoutFor b)) :
    (boot b).Valid := by
  obtain ⟨lo,hi,top⟩ := bootBounds p cross first
  have endHigh : (boot b).upperNat (b.harts-1) = metaStart b :=
    bootUpper p cross first (Nat.le_of_lt (bootCut p cross).2)
  refine ⟨p,rfl,Nat.le_refl _,?_,?_,?_,Nat.le_refl _,?_,?_,?_,?_,Nat.le_refl _⟩
  · rw [lo]; exact p.table_low
  · rw [lo]; exact cross
  · exact Nat.le_of_eq hi.symm
  · rw [hi]
  · rw [endHigh,top]; exact p.end_le
  · rw [top]; exact Nat.le_of_lt p.top.1
  rw [endHigh]; exact mapped

/-- The caller has already reserved one contiguous area up to metaStart.
Its bytes serve both pools without requiring a second allocation. -/
theorem adjacent (space : Space b m) (contents : Contents b m)
    (p : Plan b true) (cross : 2^32 < metaStart b)
    (mapped : metaStart b ≤ linearLimit)
    (first : lastBytes (layoutFor b) ≤ middleBytes (layoutFor b)) :
    (boot b).Valid ∧ Before (boot b) m := by
  have valid := bootValid p cross mapped first
  have start := space.before p mapped contents
  obtain ⟨src,backing,cells⟩ := start.copies valid.multi
  refine ⟨valid,start.stack,start.fields,start.empty,start.id,start.count,src,
    backing.src,cells,?_,?_⟩
  · intro j hj
    rw [bootTarget p cross first]
    exact backing.dest j hj
  intro j hj
  rw [bootTarget p cross first]
  exact backing.whole j hj

/-- At frameMeta the low cursor is exhausted and the high cursor
contains the first address after the AP pages. -/
theorem finalCursors (p : Plan b true) (cross : 2^32 < metaStart b)
    (first : lastBytes (layoutFor b) ≤ middleBytes (layoutFor b)) :
    (boot b).lo (b.harts-1) = 0x100000000 ∧
      (boot b).hi (b.harts-1) = BitVec.ofNat 64 (metaStart b) := by
  obtain ⟨cut,short⟩ := bootCut p cross
  constructor
  · rw [Layout.lo,Nat.min_eq_right (Nat.le_of_lt short),dst,copyStart,template.2,
      Nat.mul_comm,cut]
    rfl
  rw [Layout.hi,bootUpper p cross first (Nat.le_of_lt short)]
  rfl

end M0.Runtime.Allocation.Spill
