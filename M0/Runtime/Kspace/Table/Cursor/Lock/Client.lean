import M0.Runtime.Kspace.Table.Cursor.Lock.Enter
import M0.Runtime.Kspace.Table.Cursor.Invoke

/-! A candidate's descriptor is unchanged by the cursor caller,
the preemption counter update, the cursor prologue and root lookup. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (Read)

variable {b : BootConfig} {s t u v : State} {a root limit first : PAddr}
    {d : Nat} {x y : BitVec 32} {m n : Memory}

theorem Cell.keep {q : PAddr} {k : Nat} (h : Cell b m a limit x) (p : Plan b)
    (edit : Writes m n q k) (low : q.toNat + k ≤ Input.Tail.apPA.toNat) :
    Cell b n a limit x := by
  have before := Nat.le_trans low (h.frame.afterDataAt p 0 (by decide))
  have keep (i : Nat) (small : i < 8) (len : Nat) :
      apart q k (Slot.pa b a 0 + BitVec.ofNat 64 i) len := by
    apply Or.inl
    rw [Slot.fieldNat (h.frame.paAligned p 0 (by decide)) small]
    omega
  exact ⟨h.frame,edit.keep h.lock (keep 4 (by decide) 4),h.clear,
    edit.keep h.alive (keep 2 (by decide) 1),edit.keep h.level (keep 3 (by decide) 1)⟩

theorem fromCaller (p : Plan b) (ready : Cursor.Ready s root limit x d)
    (out : Cursor.Post s t root limit x d) (entered : New.Post t u root limit d)
    (find : Find.Post u v root limit first)
    (cell : Cell b s.mem (Find.chosen root limit first) limit y)
    (depth : 240 ≤ d := by decide +kernel) :
    Ready b v (Find.chosen root limit first) limit y d := by
  obtain ⟨m,n,rootWrite,guard,rangeWrite⟩ := out.edits
  have offset : (physical (Stack.addr d + 32)).toNat = initStackPA.toNat + (d+32) :=
    (ready.room.slot 32).2
  have layout : New.Layout d := ⟨ready.room,depth⟩
  have below : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  have base := ready.room.base.2
  have := ready.room.upper
  have start := cell.keep p rootWrite (by omega)
  have inc := start.keep p guard (by decide +kernel)
  have held := inc.keep p rangeWrite (by omega)
  refine ⟨?_,(find.keeps 2 (by decide)).trans entered.stack,find.table,
    (find.keeps 19 (by decide)).trans entered.find.start,
    (find.keeps 25 (by decide)).trans entered.bias,ready.room,depth,?_,?_⟩
  · rw [find.mem]
    exact held.keep p entered.writes (by rw [layout.base]; omega)
  · rw [find.mem]; exact entered.space
  rw [find.mem]; exact entered.locals

end M0.Runtime.Kspace.Table.Cursor.Lock
