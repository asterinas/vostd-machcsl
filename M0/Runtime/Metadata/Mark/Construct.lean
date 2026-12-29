import M0.Runtime.Metadata.Mark.Source
import M0.Runtime.Metadata.Construct.Post

/-! Returning from Segment::from_unused preserves the registers and
all published fields needed by the reverse scan. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early Allocation

open M0.Regions.Normalize

variable {b : BootConfig} {x : Scan.Interval} {s t : State}

theorem references {q : SegmentKind} {dest : PAddr} (p : Plan b)
    (run : Construct.PostAt q dest b x s t)
    (table : Table (layoutFor b).regions s.mem) (jump : Jump s.mem) (saved : Caller.Held s.mem) :
    Table (layoutFor b).regions t.mem ∧ Jump t.mem ∧ Caller.Held t.mem := by
  have area : (physical dest).toNat + 24 ≤ Caller.first.toNat := by
    obtain ⟨_,_,_,_,_,ret⟩ := run.trace
    rcases ret.dest with rfl | rfl <;> decide +kernel
  have save {a : PAddr} {k : Nat} {v : BitVec (8*k)} (word : Report.Word s.mem a k v)
      (lo : Caller.first.toNat ≤ a.toNat) (hi : a.toNat+k ≤ Input.Tail.apPA.toNat) :
      Report.Word t.mem a k v := by
    have off (x : PAddr) (n : Nat) (endAt : x.toNat + n ≤ Caller.first.toNat := by decide +kernel) :
        apart x n a k := .inl (Nat.le_trans endAt lo)
    exact run.keep p word (off _ _) (off _ _) (off _ _ area) hi
  refine ⟨table.transport ?_,jump.transport ?_,saved.transport ?_⟩
  · intro a n v old hit
    exact save old (Nat.le_trans (by decide +kernel) hit.1) (Nat.le_trans hit.2 (by decide +kernel))
  · intro a n v old lo hi
    exact save old (Nat.le_trans (by decide +kernel) lo) (Nat.le_trans hi (by decide +kernel))
  intro a v old lo hi
  exact save old lo (Nat.le_trans hi (by decide +kernel))

theorem Source.construct (h : Source b s) (p : Plan b) (run : Construct.Post b x s t) :
    Source b t := by
  obtain ⟨table,jump,saved⟩ := references p run h.table h.jump h.saved
  exact ⟨(run.regs 8).trans h.base,(run.regs 9).trans h.info,table,jump,saved⟩

end M0.Runtime.Metadata.Mark
