import M0.Runtime.Kspace.Table.Boot.FirstMapping
import M0.Runtime.Kspace.Table.Boot.Install.Positioned

/-! The first return initializes the cursor position. Later requests
preserve both descriptor counts and the same extension mask. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace DirectMap.Invoke.Next.Post

variable {b : BootConfig} {s t : State} {d : Nat} {pa target remaining : PAddr}
    {l : Page} {root a limit word : PAddr} {x y : BitVec 16}

theorem stackEnd (room : Cursor.Room d) :
    (physical (Stack.addr d + 208)).toNat + 16 ≤ initStackPA.toNat + initStackSize := by
  have start : (physical (Stack.addr d + 208)).toNat = initStackPA.toNat + (d+208) :=
    (room.slot 208).2
  have high := room.upper
  omega

theorem keep {q : PAddr} {k : Nat} {value : BitVec (8*k)}
    (post : Post s t d pa target remaining l) (room : Cursor.Room d)
    (prev : Report.Word s.mem q k value)
    (above : initStackPA.toNat + initStackSize ≤ q.toNat) : Report.Word t.mem q k value :=
  post.writes.keep prev (.inl (Nat.le_trans (stackEnd room) above))

theorem isa (post : Post s t d pa target remaining l) (room : Cursor.Room d)
    (cell : PTE.Encode.ISA s.mem word) : PTE.Encode.ISA t.mem word :=
  ⟨post.keep room cell.armed (by decide +kernel),post.keep room cell.mask (by decide +kernel)⟩

theorem metadata (post : Post s t d pa target remaining l) (room : Cursor.Room d)
    (p : Plan b) (frame : Slot.Frame b root) (held : Cursor.Lock.Held b s.mem a limit)
    (parent : Report.Word s.mem (Slot.pa b root 0) 2 x)
    (child : Report.Word s.mem (Slot.pa b a 0) 2 y) :
    Cursor.Lock.Held b t.mem a limit ∧
    Report.Word t.mem (Slot.pa b root 0) 2 x ∧ Report.Word t.mem (Slot.pa b a 0) 2 y :=
  ⟨held.keep p post.writes (stackEnd room),
   post.keep room parent (Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))),
   post.keep room child (Nat.le_trans Cursor.Dfs.Root.stackBelow (held.frame.afterDataAt p 0 (by decide)))⟩

end DirectMap.Invoke.Next.Post

namespace Boot

theorem FirstMapping.cursor {img : Image} {b : BootConfig} {s t : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32} (h : FirstMapping img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.New.Return.Positioned t.mem (a+4096) b.limit cursorDepth
      (Stack.addr cursorDepth + 48) (direct (2^30)) := by
  obtain ⟨_,prior,post⟩ := h
  obtain ⟨_,_,_,obj,_⟩ := prior.fields p cov small
  have moved := obj.initial.advance cursorRoom post (.inl (by decide +kernel))
  rw [DirectMap.Forward.directStart] at moved
  exact moved

end Boot
end M0.Runtime.Kspace.Table
