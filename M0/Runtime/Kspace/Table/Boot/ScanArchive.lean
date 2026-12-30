import M0.Runtime.Kspace.Table.Cursor.Approach.Lock
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Push
import M0.Runtime.Kspace.Table.Cached.Protect

/-! A root lock changes the root's lock word, while all child
descriptors remain available. The cursor and DFS stack writes,
including the guard increment, lie below the descriptor region. -/
namespace M0.Runtime.Kspace.Table.Cached.Archive
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t u : State} {a limit first : PAddr} {x : BitVec 32}
    {d : Nat} {y : View} {used pending : List PAddr}

theorem approach (h : Archive b a y used pending s.mem) (p : Plan b)
    (room : Cursor.Room d) (depth : 240 ≤ d)
    (post : Cursor.Approach.Post s t a limit first x d) : Archive b a y used pending t.mem := by
  obtain ⟨initial,frame,start,entered,find⟩ := post
  obtain ⟨m,n,root,guard,range⟩ := start.edits
  have above : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  have pos : (physical (Stack.addr d + 32)).toNat = initStackPA.toNat + (d+32) :=
    (room.slot 32).2
  have base := room.base.2
  have := room.upper
  have layout : Cursor.New.Layout d := ⟨room,depth⟩
  rw [find.mem]
  have stored := (h.below p root (by omega)).below p guard (by decide +kernel)
  exact (stored.below p range (by omega)).below p entered.writes (by rw [layout.base]; omega)

theorem directed (h : Archive b a y used pending s.mem) (p : Plan b)
    (room : Cursor.Room d) (depth : 240 ≤ d) (wide : Cursor.wide limit = true)
    (post : Cursor.Approach.Locked b s t a limit first x d) :
    Archive b a y used pending t.mem := by
  obtain ⟨v,_,approach,_,acquired⟩ := post
  have kept := h.approach p room depth approach
  rw [Cursor.Find.chosen,ite_eq_left wide] at acquired
  obtain ⟨m,stamp,save⟩ := acquired.edits
  have field := Cursor.Lock.fieldAt p kept.frame
  have locked := kept.descriptor p kept.frame stamp (by omega) (by omega)
    (.inr (.inr ⟨.inl rfl,by omega⟩))
  have layout : Cursor.New.Layout d := ⟨room,depth⟩
  have off : (physical (Cursor.New.sp d + 128)).toNat = initStackPA.toNat + (d-240+128) :=
    (layout.slot 128).2
  have := room.upper
  have above : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact locked.below p save (by omega)

theorem started {r : Cursor.Dfs.Start.Slice} (h : Archive b a y used pending s.mem) (p : Plan b)
    (room : Cursor.Dfs.Start.Room d) (post : Cursor.Dfs.Start.Post b s u a d r) :
    Archive b a y used pending u.mem := by
  have := room.upper
  have above : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact h.below p post.writes (by rw [room.beginAt]; omega)

end M0.Runtime.Kspace.Table.Cached.Archive
