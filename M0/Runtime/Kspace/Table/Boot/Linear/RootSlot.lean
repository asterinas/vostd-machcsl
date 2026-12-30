import M0.Runtime.Kspace.Table.Boot.FirstMapping

/-! The first Cursor::new call stores the caller's root descriptor in
the first stack word. The guard array starts 48 bytes later. Keep the
root across the first DFS and all calls returning from CursorMut::map. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {img : Image} {b : BootConfig} {s t u v z : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32}

abbrev Linear.RootSlot (m : Memory) (a : PAddr) :=
  Word m (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0)

open Linear (RootSlot)

theorem Linear.RootSlot.after {m n : Memory} {q : PAddr} {k : Nat}
    (old : RootSlot m a) (edit : Writes m n q k)
    (sep : apart q k (physical (Stack.addr cursorDepth)) 8 := by decide +kernel) :
    RootSlot n a :=
  edit.keep old sep

theorem Scanned.rootSlot (h : Scanned img b v r a x) (p : Plan b)
    (small : Cursor.wide b.limit = false) (child : Slot.Frame b (a+4096)) :
    RootSlot v.mem a := by
  obtain ⟨_,_,dir,start,_,trace⟩ := h
  rw [small,ite_eq_right (by decide : false ≠ true)] at trace
  obtain ⟨_,_,_,_,⟨_,_,call,frame,find⟩,_,acquire⟩ := dir
  rw [Cursor.Find.chosen,small,ite_eq_right (by decide : false ≠ true)] at acquire
  obtain ⟨_,lock,save⟩ := acquire.edits
  rw [find.mem] at lock
  rw [trace.mem]
  have ptr : RootSlot _ a := call.frame
  have high := Cursor.Lock.high p child
  have locked := (ptr.after frame.writes).after lock (.inr (Nat.le_trans (by decide +kernel) high))
  exact (locked.after save).after start.writes

theorem Inspected.rootSlot (h : Inspected img b v r a x) (p : Plan b)
    (small : Cursor.wide b.limit = false) (child : Slot.Frame b (a+4096)) :
    RootSlot v.mem a := by
  obtain ⟨_,⟨_,⟨_,_,scan,finished,_⟩,atMap⟩,_,_,enter,test,call⟩ := h
  obtain ⟨_,pack,output⟩ := finished.edits
  obtain ⟨_,_,_,_,stage⟩ := finished.prepared
  obtain ⟨_,copy,_,_,_,_,init,request⟩ := atMap.moved
  obtain ⟨_,header,slot⟩ := init.edits
  rw [call.mem,test.mem]
  have packed := ((scan.rootSlot p small child).after pack).after output
  have copied := (packed.after stage.writes).after copy.writes
  exact (((copied.after header).after slot).after request).after enter.writes

theorem Install.Finished.rootSlot {src : State} {child pa : PAddr} {i : Nat} {n : BitVec 16}
    (h : Install.Finished b src s t z child pa i)
    (post : Install.Post b s t child pa word i n) (p : Plan b) (frame : Slot.Frame b child)
    (old : RootSlot s.mem a) : RootSlot z.mem a := by
  obtain ⟨_,v,⟨_,_,_,_,restored,out⟩,tail,moved⟩ := h
  have saved : RootSlot v.mem a := by
    rw [tail.mem]
    exact post.aboveAfterReturn p frame restored out old (by decide +kernel) (by decide +kernel)
  obtain ⟨_,spill,update⟩ := moved.edits
  exact (saved.after spill).after update

end M0.Runtime.Kspace.Table.Boot
