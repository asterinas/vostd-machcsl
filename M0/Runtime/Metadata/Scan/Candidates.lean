import M0.Runtime.Metadata.Scan.Coverage

/-! The successful mapper has consumed at least one new frame.
The scan visits the earlier AP allocations and every table frame.
The descriptor pages form a separate interval and are never returned
as early allocations, even on a high-pool fallback. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL Pools FrameMeta Allocation Borrow
open Cursors (afterMetadata)

set_option maxRecDepth 32768

def apUsed (b : BootConfig) : Interval := ⟨Allocation.table b,(descriptorCursor b).tail⟩

def added (b : BootConfig) (c : Cursors) : Pool → Interval
  | .low => ⟨(afterMetadata b).low.tail,c.low.tail⟩
  | .high => ⟨(afterMetadata b).high.tail,c.high.tail⟩

def metadata (b : BootConfig) : Interval := ⟨(Track.region b).base,(Track.region b).stop⟩

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {n : Nat}

theorem apUsed_ordered (p : Plan b) : (apUsed b).lo ≤ (apUsed b).hi := by
  change (Allocation.table b).toNat ≤ (BitVec.ofNat 64 (metaStart b)).toNat
  rw [p.base,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt p.capacity.low (by decide))]
  unfold metaStart copyStart copiesStart
  omega

private theorem stop_addr (p : Plan b) :
    (metadata b).hi = (selectedCursor b).tail + BitVec.ofNat 64 (bytesFor b.ram) := by
  apply BitVec.eq_of_toNat_eq
  change (Track.region b).stop.toNat = _
  rw [stop_eq p, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (Captured.descriptorRegion p).inside.2
  have := p.valid.top
  omega

theorem low_bounds (p : Plan b) (low : lowRoom b) :
    (metadata b).lo = (descriptorCursor b).tail ∧
    (metadata b).hi = (afterMetadata b).low.tail ∧
    (metadata b).hi.toNat ≤ 2^32 ∧
    (afterMetadata b).high.tail = (Arena.ofBoot b).highBase := by
  have base : selectedCursor b = descriptorCursor b := ite_eq_left low
  refine ⟨congrArg Allocator.Cursor.tail base,?_,?_,?_⟩
  · rw [stop_addr p,base]
    simp only [afterMetadata,remainingLow,ite_eq_left low,Allocator.Cursor.advance]
  · change (Track.region b).stop.toNat ≤ _
    rw [stop_eq p,base,descriptorCursor,BitVec.toNat_ofNat]
    have := low.low
    omega
  simp only [afterMetadata,remainingHigh,ite_eq_left low]
  rfl

theorem high_bounds (p : Plan b) (high : ¬lowRoom b) :
    (metadata b).lo = (Arena.ofBoot b).highBase ∧
    (metadata b).hi = (afterMetadata b).high.tail ∧
    (afterMetadata b).low.tail = (descriptorCursor b).tail := by
  have base : selectedCursor b = highCursor b := ite_eq_right high
  refine ⟨congrArg Allocator.Cursor.tail base,?_,?_⟩
  · rw [stop_addr p,base]
    simp only [afterMetadata,remainingHigh,ite_eq_right high,Allocator.Cursor.advance]
  simp only [afterMetadata,remainingLow,ite_eq_right high]

theorem candidates (p : Plan b) (supply : Captured.Supply b c r)
    (progress : Cursors.Progress (afterMetadata b) c n) (a : PAddr) :
    (∃ i ∈ (model b c).pieces, ((model b c).piece i).contains a) ↔
      (apUsed b).contains a ∨ (added b c .low).contains a ∨ (added b c .high).contains a := by
  rw [Model.coverage]
  change (((Allocation.table b ≤ a ∧ a < c.low.tail) ∨
    ((Arena.ofBoot b).highBase ≤ a ∧ a < c.high.tail)) ∧
    ¬((metadata b).lo ≤ a ∧ a < (metadata b).hi)) ↔ _
  have splitHigh : c.high.tail.toNat ≤ (Arena.ofBoot b).highBase.toNat ∨
      2^32 ≤ (Arena.ofBoot b).highBase.toNat := by
    rcases Nat.lt_or_ge (Arena.ofBoot b).highBase.toNat c.high.tail.toNat with lt | le
    · apply Or.inr
      apply (highActive p supply ?_).1
      rw [Interval.nonempty,BitVec.ult_eq_decide,decide_eq_true_eq]
      exact lt
    exact .inl le
  have cap := Nat.le_trans supply.valid.low.ordered
    (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat supply.low)) (Arena.ofBoot b).below)
  have old : (Allocation.table b).toNat ≤ (descriptorCursor b).tail.toNat := apUsed_ordered p
  have ordered : (metadata b).lo.toNat < (metadata b).hi.toNat := Scan.ordered p
  have left := progress.low
  have right := progress.high
  simp only [Interval.contains,apUsed,added,BitVec.lt_def,BitVec.le_def]
  by_cases low : lowRoom b
  · obtain ⟨start,stop,_,high⟩ := low_bounds p low
    rw [start,stop] at ordered ⊢
    rw [high] at right ⊢
    omega
  obtain ⟨start,stop,lo⟩ := high_bounds p low
  rw [start,stop] at ordered ⊢
  rw [lo] at left ⊢
  omega

theorem firstSome (p : Plan b) (supply : Captured.Supply b c r)
    (progress : Cursors.Progress (afterMetadata b) c n) (positive : 0 < n) :
    (model b c).first.isSome = true := by
  have moved : (afterMetadata b).low.tail.toNat < c.low.tail.toNat ∨
      (afterMetadata b).high.tail.toNat < c.high.tail.toNat := by
    have := progress.total
    omega
  have existsPage : ∃ a, (added b c .low).contains a ∨ (added b c .high).contains a := by
    rcases moved with low | high
    · exact ⟨_,.inl ⟨Nat.le_refl _,low⟩⟩
    exact ⟨_,.inr ⟨Nat.le_refl _,high⟩⟩
  obtain ⟨a,hit⟩ := existsPage
  obtain ⟨i,mem,_⟩ := (candidates p supply progress a).mpr (.inr hit)
  rw [Model.first_eq]
  cases h : (model b c).pieces with
  | nil => rw [h] at mem; contradiction
  | cons => rfl

end M0.Runtime.Metadata.Scan
