import M0.Runtime.FrameAllocator.Advance.Link
import M0.Runtime.FrameAllocator.Schedule.Coverage

/-! The forward handoff is the complement of the earlier descriptor
claims. For every tracked page, being unclaimed is equivalent to being
inside one scheduled interval. The order excludes duplicate handoffs. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open Scan (Interval)
open Schedule (Job)

set_option maxHeartbeats 1300000
set_option maxRecDepth 65536

def value (b : BootConfig) (c : Cursors) (x : Job) :=
  x.value (lower b c.low.tail) (upper b c.high.tail)

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {a : PAddr} {m : Memory}

private theorem inside {l z : Nat} (lt : l < z) (top : z < 2^64) :
    (source (span l z 8)).contains a ↔ l ≤ a.toNat ∧ a.toNat < z := by
  obtain ⟨start,_,stop⟩ := span_eq lt top 8
  rw [Interval.contains,BitVec.lt_def,BitVec.le_def,Schedule.source_stop (by rw [stop]; exact top),stop]
  change (span l z 8).start.toNat ≤ _ ∧ _ ↔ _
  rw [start]

theorem usable {l : RegionLayout} (ok : l.Valid) (a : PAddr) :
    (∃ row ∈ l.regions, row.tag = 8 ∧ (source row).contains a) ↔
      (l.ram.base ≤ a.toNat ∧ a.toNat < l.kernelStart) ∨
      (l.kernelEnd ≤ a.toNat ∧ a.toNat < l.dtbStart) ∨
      (l.dtbEnd ≤ a.toNat ∧ a.toNat < l.ram.limit) := by
  have final := Nat.lt_trans ok.after ok.top
  have dtb := Nat.lt_trans ok.blob final
  have start := Nat.lt_trans ok.kernel (Nat.lt_trans ok.gap dtb)
  have tag (lo hi v) : (span lo hi v).tag = v := rfl
  simp only [RegionLayout.regions,RegionLayout.main,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,exists_or,exists_eq_left,tag,
    (by decide : (1 : BitVec 8) ≠ 8),(by decide : (4 : BitVec 8) ≠ 8),
    (by decide : (5 : BitVec 8) ≠ 8),false_and,true_and,false_or,inside ok.before start,
    inside ok.gap dtb,inside ok.after ok.top]

private theorem inTable (p : Plan b) (f : Slot.Frame b a) :
    (∃ row ∈ (layoutFor b).regions, row.tag = 8 ∧ (source row).contains a) ↔
      b.ram.contains a 4096 ∧ ¬(Mark.interval b .kernel).contains a ∧
        ¬(Mark.interval b .dtb).contains a := by
  obtain ⟨_,ks,ke,ds,de⟩ := Mark.positions p
  have top : a.toNat < (layoutFor b).ram.limit := Nat.lt_of_lt_of_eq f.upper (FrameMeta.endpoints p.valid).2
  have aligned := f.aligned
  have page := p.layout.topPage
  obtain ⟨_,before,kernel,gap,blob,last,_⟩ := p.layout
  rw [usable p.layout]
  simp only [Interval.contains,BitVec.le_def,BitVec.lt_def,ks,ke,ds,de]
  change _ ↔ ((layoutFor b).ram.base ≤ a.toNat ∧ a.toNat+4096 ≤ (layoutFor b).ram.limit) ∧ _
  omega

theorem unclaimed (p : Plan b) (supply : Captured.Supply b c r) (f : Slot.Frame b a) :
    (∃ job ∈ schedule b c, (value b c job).contains a) ↔ Mark.Unclaimed b c a := by
  have kernel := M0.Runtime.Metadata.Mark.separated f.aligned (x := Mark.interval b .kernel)
    (fun _ => (Mark.bounds p .kernel).loAligned)
  have blob := M0.Runtime.Metadata.Mark.separated f.aligned (x := Mark.interval b .dtb)
    (fun _ => (Mark.bounds p .dtb).loAligned)
  have pool (k : Scan.Pool) := M0.Runtime.Metadata.Mark.separated f.aligned (x := (Scan.model b c).used k)
    (fun active => (Scan.usedBounds p supply k active).loAligned)
  unfold value schedule
  rw [Schedule.coverage,inTable p f]
  constructor
  · rintro ⟨⟨ram,k,d⟩,low,high⟩
    exact ⟨ram,kernel.mpr k,blob.mpr d,(pool .low).mpr low,(pool .high).mpr high⟩
  intro h
  exact ⟨⟨h.ram,kernel.mp h.kernel,blob.mp h.dtb⟩,(pool .low).mp h.low,(pool .high).mp h.high⟩

theorem unused (p : Plan b) (supply : Captured.Supply b c r)
    (state : Mark.Classified b c m) (f : Slot.Frame b a) :
    (∃ job ∈ schedule b c, (value b c job).contains a) ↔ Slot.Cell b m a :=
  (unclaimed p supply f).trans (state.unclaimed f).symm

theorem sorted (p : Plan b) (c : Cursors) :
    (schedule b c).Pairwise (fun i j => Earlier (value b c i) (value b c j)) :=
  Schedule.ordered (lower b c.low.tail) (upper b c.high.tail) _ 0
    (fun row hit => Nat.lt_of_le_of_lt (p.layout.partition.bounds.2 row hit).2 p.layout.top)
    p.layout.partition.separated

theorem distinct (p : Plan b) {i j : Job} {xs : List Job} {u v : PAddr}
    (suf : (i::xs) <:+ schedule b c) (mem : j ∈ xs)
    (first : (value b c i).contains u) (later : (value b c j).contains v) : u < v :=
  (List.pairwise_cons.mp ((sorted p c).sublist suf.sublist)).1 j mem first later

end M0.Runtime.FrameAllocator.Advance
