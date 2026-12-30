import M0.Runtime.Kspace.Table.Cursor.Lock.Held
import M0.Runtime.Kspace.Table.DirectMap.Initial.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Frame
import M0.Runtime.Kspace.Table.DirectMap.Link

/-! The retained descriptor is above the cursor, the result staging
area, the memcpy destination and the mapping call frame. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m n : Memory} {a limit q : PAddr}
    {s t u v : State} {x : BitVec 32} {d k : Nat}

theorem Held.stack (h : Held b m a limit) (p : Plan b) (room : Room d) (i : Nat)
    (edit : Writes m n (physical (Stack.addr d + BitVec.ofNat 64 i)) k)
    (al : i % 8 = 0 := by decide) (atWord : i + 8 ≤ 328 := by decide)
    (hi : i + k ≤ 328 := by decide) : Held b n a limit := by
  have := room.upper
  exact h.keep p edit (by rw [(room.slot i al atWord).2]; omega)

theorem Held.finish (h : Held b s.mem a limit) (p : Plan b)
    (layout : New.Layout d) (done : Approach.Finished s u t a limit d) :
    Held b t.mem a limit := by
  obtain ⟨_,pack,result⟩ := done.edits
  obtain ⟨_,_,_,_,stage⟩ := done.prepared
  have off : (physical (New.sp d + 64)).toNat =
      initStackPA.toNat + (d-240+64) := (layout.slot 64).2
  have := layout.room.upper
  have packed := h.keep p pack (by omega)
  exact (packed.stack p layout.room 208 result).stack p layout.room 160 stage.writes

theorem Held.atMap (h : Held b s.mem a limit) (p : Plan b) (room : Room d)
    (done : DirectMap.Post s t a limit d) : Held b t.mem a limit := by
  obtain ⟨_,copy,_,_,_,_,init,request⟩ := done.moved
  obtain ⟨_,header,slot⟩ := init.edits
  have copied := h.stack p room 80 copy.writes
  have moved := (copied.stack p room 48 header).stack p room 208 slot
  exact moved.stack p room 208 request

theorem Held.inspected {child : PAddr}
    (h : Held b s.mem (Find.chosen a limit child) limit) (p : Plan b)
    (ready : DirectMap.Enter.Ready s (Find.chosen a limit child) d limit)
    (done : DirectMap.Initial.Post s t a child limit d) :
    Held b t.mem (Find.chosen a limit child) limit := by
  obtain ⟨_,_,enter,test,call⟩ := done
  rw [call.mem,test.mem]
  have := ready.room.upper
  exact h.keep p enter.writes (by rw [ready.origin.2]; omega)

end M0.Runtime.Kspace.Table.Cursor.Lock
