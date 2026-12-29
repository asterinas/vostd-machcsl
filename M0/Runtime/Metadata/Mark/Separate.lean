import M0.Runtime.Metadata.Mark.Geometry
import M0.Runtime.Metadata.Inventory.Spec

/-! Both live cursors remain in usable regions. Hence no new segment
for EARLY_INFO may overlap an earlier allocation. The descriptor
pages are the sole occupied span omitted by the allocator scan. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early FrameMeta Allocation Borrow M0.Regions.Normalize Pools
open Scan (Interval model metadata)
open Cursors (afterMetadata)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {k j : Kind}
    {a : PAddr} {n : Nat} {s t : State}

def consumed (b : BootConfig) (c : Cursors) (a : PAddr) :=
  ((model b c).used .low).contains a ∨ ((model b c).used .high).contains a

theorem usable (p : Plan b) (supply : Captured.Supply b c r) (used : consumed b c a) :
    (layoutFor b).kernelEnd ≤ a.toNat ∧
      (a.toNat < (layoutFor b).dtbStart ∨ (layoutFor b).dtbEnd ≤ a.toNat) := by
  rcases used with low | high
  · change Allocation.table b ≤ a ∧ a < c.low.tail at low
    have lim := supply.valid.low.ordered
    rw [supply.low] at lim
    change c.low.tail.toNat ≤ (lowEnd (layoutFor b)).toNat at lim
    rw [lowEnd_eq] at lim
    exact ⟨Nat.le_trans (Nat.le_of_eq p.base.symm) low.1,
      .inl (Nat.lt_of_lt_of_le low.2 (Nat.le_trans lim (Nat.min_le_left ..)))⟩
  obtain ⟨start,_,ord,_⟩ := Scan.highActive p supply (Interval.nonempty_of_contains high)
  have kernel : (layoutFor b).kernelEnd ≤ 2^32 := by rw [← p.base,p.table_eq]; decide +kernel
  refine ⟨Nat.le_trans kernel (Nat.le_trans start high.1),?_⟩
  have lo : (highStart (layoutFor b)).toNat ≤ a.toNat := high.1
  have hi := Nat.lt_of_lt_of_le high.2 ord
  rw [supply.high] at hi
  change a.toNat < (highEnd (layoutFor b)).toNat at hi
  have endAt := Nat.lt_trans p.layout.after p.layout.top
  simp only [highStart,highEnd,lastBase,BitVec.toNat_ofNat] at lo hi
  split at lo
  · omega
  next shorter =>
    rw [ite_eq_right shorter] at hi
    split at hi <;> omega

theorem descriptorsUsed (p : Plan b) (pages : Cursors.Progress (afterMetadata b) c n)
    (hit : (metadata b).contains a) : consumed b c a := by
  by_cases low : lowRoom b
  · obtain ⟨start,stop,_⟩ := Scan.low_bounds p low
    rw [Interval.contains,start,stop] at hit
    exact .inl ⟨Nat.le_trans (Scan.apUsed_ordered p) hit.1,Nat.lt_of_lt_of_le hit.2 pages.low⟩
  obtain ⟨start,stop,_⟩ := Scan.high_bounds p low
  rw [Interval.contains,start,stop] at hit
  exact .inr ⟨hit.1,Nat.lt_of_lt_of_le hit.2 pages.high⟩

private theorem onlyDescriptors (p : Plan b) (supply : Captured.Supply b c r)
    (used : consumed b c a) (hit : (interval b k).contains a) : k = .descriptors := by
  obtain ⟨lo,hi⟩ := usable p supply used
  obtain ⟨base,_,ke,ds,de⟩ := positions p
  have start := Nat.lt_trans p.layout.before p.layout.kernel
  rw [Interval.contains,BitVec.le_def,BitVec.lt_def] at hit
  cases k <;> first | rfl | omega

theorem outside (p : Plan b) (supply : Captured.Supply b c r)
    (hit : (interval b k).contains a) :
    Inventory.Outside (model b c) (model b c).pieces a := by
  intro i mem inside
  obtain ⟨used,off⟩ := ((model b c).coverage a).mp ⟨i,mem,inside⟩
  cases onlyDescriptors p supply used hit
  exact off hit

theorem fresh (p : Plan b) (supply : Captured.Supply b c r) (h : Inventory.Post b c s t)
    (k : Kind) : Construct.Fresh b (interval b k) t.mem :=
  fun a hit valid => h.cell a valid (outside p supply hit)

theorem disjoint (p : Plan b) (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) (ne : k ≠ j)
    (hit : (interval b k).contains a) : ¬ (interval b j).contains a := by
  intro other
  by_cases first : k = .descriptors
  · subst k
    exact ne (onlyDescriptors p supply (descriptorsUsed p pages hit) other).symm
  by_cases second : j = .descriptors
  · subst j
    exact ne (onlyDescriptors p supply (descriptorsUsed p pages other) hit)
  obtain ⟨base,ks,ke,ds,_⟩ := positions p
  have start := p.layout.before
  have last := p.layout.gap
  have kernel := p.layout.kernel
  simp only [Interval.contains,BitVec.le_def,BitVec.lt_def] at hit other
  cases k <;> cases j <;> first | contradiction | omega

end M0.Runtime.Metadata.Mark
