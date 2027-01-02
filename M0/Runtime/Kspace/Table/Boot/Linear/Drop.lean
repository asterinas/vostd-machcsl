import M0.Runtime.Kspace.Table.Boot.Linear.Boundary
import M0.Runtime.Kspace.Table.DirectMap.Drop.Link

/-! The complete GiB route transfers all four cursor tags to the
empty state. The guard itself is still locked when the release DFS
takes ownership of its descriptor and subtree bounds. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

variable {img : Image} {b : BootConfig} {src s t : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32}

structure Dropped (b : BootConfig) (t : State) (a word : PAddr) : Prop where
  root : Slot.Frame b a
  region : Memset.Region b.ram (a+4096) 4096
  held : Cursor.Lock.Held b t.mem (a+4096) b.limit
  parent : Report.Word t.mem (Slot.pa b a 0) 2 256
  child : Report.Word t.mem (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 (count b))
  isa : PTE.Encode.ISA t.mem word b.harts
  args : Drop.Args t cursorDepth (a+4096) b.limit Drop.returnPC

theorem Reached.drop (h : Reached img b src s r a x word) (zero : b.limit.toNat % 2^30 = 0) :
    Drop.Ready s cursorDepth (a+4096) b.limit := by
  obtain ⟨_,loop,_⟩ := h.finished zero
  exact ⟨loop.room,by decide +kernel,loop.space,loop.stack,_,h.live.cursor.object⟩

theorem Reached.dropped (h : Reached img b src s r a x word) (p : Plan b)
    (post : Drop.Post s t cursorDepth (a+4096) b.limit) :
    Dropped b t a word := by
  have saved := post.writes
  have after {q} (frame : Slot.Frame b q) :=
    Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
  exact ⟨h.live.root,h.live.region,h.live.held.keep p saved (Nat.le_refl _),
    saved.keep h.live.parent (.inl (after h.live.root)),
    saved.keep h.live.child (.inl (after h.live.held.frame)),
    h.live.isa.stack saved (by decide +kernel),post.toArgs⟩

end M0.Runtime.Kspace.Table.Boot.Linear
