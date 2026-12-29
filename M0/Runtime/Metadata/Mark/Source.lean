import M0.Runtime.Metadata.Mark.Jump
import M0.Runtime.Metadata.Mark.Resume
import M0.Runtime.Metadata.Borrow.Slot.Preserve
import M0.Runtime.Metadata.Scan.Spec

/-! The reverse scan uses s0 for EARLY_INFO and s1 to reload the
tracking interval. The first pointer came through the logger's spill,
the second was formed by AUIPC before the allocator snapshot. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early Allocation Borrow M0.Regions.Normalize

structure Source (b : BootConfig) (s : State) : Prop where
  base : s.regs.get 8 = KA.earlyInfo
  info : s.regs.get 9 = Borrow.returnPC + 6 + 0x21000
  table : Table (layoutFor b).regions s.mem
  jump : Jump s.mem
  saved : Caller.Held s.mem

variable {b : BootConfig} {origin s q out u v t : State}
    {n : BitVec 32} {xs : Bytes} {m : Scan.Model} {d : Track.Region}
    {arena : Pools.Arena} {low high : PAddr}

theorem Source.scan (h : Source b s) (step : Scan.Progress s t) : Source b t :=
  ⟨step.frame.trans h.base,step.info.trans h.info,h.table.keep step.edit,h.jump.keep step.edit,
    h.saved.transport fun word lo _ =>
      step.edit.keep word (.inl (Nat.le_trans (by decide +kernel) lo))⟩

theorem Source.inventory (p : Plan b) (s0 : origin.regs.get 8 = KA.earlyInfo)
    (table : Table (layoutFor b).regions origin.mem) (jump : Jump origin.mem)
    (saved : Caller.Held origin.mem)
    (done : Descriptor.Done b origin xs s)
    (left : Leave.Post s.regs n q out) (track : Track.Post out u d)
    (snap : Snapshot.Post u v arena low high) (scan : Scan.Post m v t) (writes : Slot.Retained s.mem v.mem) :
    Source b t := by
  have restored : out.regs.get 8 = s.regs.get 8 :=
    left.saved (8,208) (List.mem_of_getElem? (i := 1) rfl)
  have save {a : PAddr} {k : Nat} {v' : BitVec (8*k)} (word : Report.Word origin.mem a k v')
      (lo : Caller.first.toNat ≤ a.toNat) (hi : a.toNat+k ≤ initRoPA.toNat + initRoSize) :
      Report.Word v.mem a k v' := by
    apply writes.keep _ (.inr ⟨lo,hi⟩)
    refine Borrow.preserved p done word ?_
    have bound : initRoPA.toNat + initRoSize < Input.Tail.apPA.toNat := by decide +kernel
    refine ⟨⟨Nat.le_trans hi (Nat.le_of_lt bound),by omega⟩,
      .inl (Nat.le_trans (by decide +kernel) lo),?_,?_,?_,?_⟩
    all_goals exact .inr (Nat.le_trans hi (by decide +kernel))
  refine Source.scan ?_ scan.toProgress
  refine ⟨(snap.keeps 8 (by decide)).trans ((track.keeps 8 (by decide)).trans
      (restored.trans (done.s0.trans s0))),
    (snap.keeps 9 (by decide)).trans track.info,(table.descriptors p done).keep writes.below,
    jump.transport ?_,saved.transport ?_⟩
  · intro a k v' word lo hi
    exact save word (Nat.le_trans (by decide +kernel) lo) hi
  intro a v' word lo hi
  exact save word lo (Nat.le_trans hi (by decide +kernel))

end M0.Runtime.Metadata.Mark
