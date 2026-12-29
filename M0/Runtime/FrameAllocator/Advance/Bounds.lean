import M0.Runtime.FrameAllocator.Advance.Geometry

/-! Every scheduled interval is nonempty, page-aligned, and lies
within the tracked range. Empty exclusions need no endpoint bounds.
Even a disabled high pool may therefore use an arbitrary sentinel. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open Scan (Interval Bounds Side)
open Schedule (Job)

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {x : Job} {m : Memory}

private theorem pages {lo hi : Nat} {rs : List Region} {row : Region}
    (partition : Partition lo hi rs) (mem : row ∈ rs) :
    row.start.toNat < row.stop ∧ row.start.toNat % 4096 = 0 ∧ row.stop % 4096 = 0 := by
  induction rs generalizing lo with
  | nil => contradiction
  | cons y rs ih =>
    obtain ⟨eq,pos,start,size,rest⟩ := partition
    rcases List.mem_cons.mp mem with rfl | later
    · unfold Region.stop
      omega
    exact ih rest later

theorem rowBounds (p : Plan b) {row : Region} (mem : row ∈ (layoutFor b).regions)
    (tag : row.tag = 8) : Bounds b (source row) := by
  obtain ⟨pos,align,stop⟩ := pages p.layout.partition mem
  have bound := (p.layout.partition.bounds.2 row mem).2
  have last := Schedule.source_stop (Nat.lt_of_le_of_lt bound p.layout.top)
  have contains : (source row).contains row.start := by
    exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_eq pos last.symm⟩
  have location := (usable p.layout _).mp ⟨row,mem,tag,contains⟩
  have first : (layoutFor b).ram.base ≤ row.start.toNat := by
    have := p.layout.before
    have := p.layout.kernel
    have := p.layout.gap
    have := p.layout.blob
    omega
  have base : (FrameMeta.trackedStart b).toNat ≤ (layoutFor b).ram.base :=
    Nat.le_trans (Nat.le_of_eq (Mark.tracked p)) (FrameMeta.trackedBounds b.ram).1
  exact ⟨Nat.le_trans base first,Nat.le_trans (Nat.le_of_eq last)
    (Nat.le_trans bound (Nat.le_of_eq (FrameMeta.endpoints p.valid).2.symm)),align,last.symm ▸ stop⟩

private theorem cutBounds {a d : Interval} (input : Bounds b a)
    (excluded : d.nonempty = true → Bounds b d)
    (k : Side) (pos : ((cut a d).get k).nonempty = true) :
    Bounds b ((cut a d).get k) := by
  unfold cut at pos ⊢
  split
  · rename_i active
    have cover := excluded active
    have lt := Interval.positive active
    cases k
    · simp only [Pair.get,Interval.before]
      split
      · exact input
      exact ⟨input.lower,Nat.le_trans (Nat.le_of_lt lt) cover.upper,input.loAligned,cover.loAligned⟩
    simp only [Pair.get,Interval.after]
    split
    · exact input
    exact ⟨Nat.le_trans cover.lower (Nat.le_of_lt lt),input.upper,cover.hiAligned,input.hiAligned⟩
  rename_i empty
  rw [ite_eq_right empty] at pos
  cases k
  · exact input
  exact False.elim (empty pos)

theorem bounded (p : Plan b) (supply : Captured.Supply b c r) (mem : x ∈ schedule b c) :
    Construct.SpanOK b (value b c x) := by
  obtain ⟨ys,zs,eq⟩ := List.mem_iff_append.mp mem
  have suffix : (x::zs) <:+ schedule b c := ⟨ys,eq.symm⟩
  obtain ⟨_,lt,row,tag,more,part,_⟩ := Schedule.locate suffix
  have present := List.getElem_mem lt
  rw [row] at present
  obtain ⟨outer,inner⟩ := (Iterator.mem_visits ..).mp (part.mem List.mem_cons_self)
  have first := cutBounds (rowBounds p present tag) (Scan.usedBounds p supply .low) x.item.outer outer
  exact ⟨cutBounds first (Scan.usedBounds p supply .high) x.item.inner inner,Interval.positive inner⟩

theorem free (p : Plan b) (supply : Captured.Supply b c r)
    (state : Mark.Classified b c m) (mem : x ∈ schedule b c) {a : PAddr}
    (hit : (value b c x).contains a) (aligned : a.toNat % 4096 = 0) :
    Slot.Frame b a ∧ Slot.Cell b m a := by
  have valid := (bounded p supply mem).toBounds.frame hit aligned
  exact ⟨valid,(unused p supply state valid).mp ⟨x,mem,hit⟩⟩

theorem begins (p : Plan b) (supply : Captured.Supply b c r) (mem : x ∈ schedule b c) :
    (value b c x).contains (value b c x).lo ∧ Slot.Frame b (value b c x).lo ∧
      (value b c x).lo ≠ 0 := by
  have ok := bounded p supply mem
  have hit : (value b c x).contains (value b c x).lo := ⟨Nat.le_refl _,ok.nonempty⟩
  have valid := ok.toBounds.frame hit ok.loAligned
  have ram := ((unclaimed p supply valid).mp ⟨x,mem,hit⟩).ram
  refine ⟨hit,valid,?_⟩
  intro zero
  have low : (layoutFor b).ram.base ≤ (value b c x).lo.toNat := ram.1
  rw [zero] at low
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le p.layout.low low)

theorem firstMem (p : Plan b) (supply : Captured.Supply b c r) : first b ∈ schedule b c := by
  have head := firstHead p supply
  cases eq : schedule b c with
  | nil => rw [eq] at head; contradiction
  | cons y ys =>
    rw [eq,List.head?_cons] at head
    exact Option.some.inj head ▸ List.mem_cons_self

theorem firstFree (p : Plan b) (supply : Captured.Supply b c r)
    (state : Mark.Classified b c m) : Slot.Frame b b.base ∧ Slot.Cell b m b.base := by
  apply free p supply state (firstMem p supply) _ ((FrameMeta.endpoints p.valid).1.symm ▸ p.valid.basePage)
  rw [value,firstValue p supply]
  exact ⟨Nat.le_refl _,Submit.ordered p⟩

end M0.Runtime.FrameAllocator.Advance
