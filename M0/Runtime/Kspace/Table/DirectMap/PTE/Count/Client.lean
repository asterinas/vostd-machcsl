import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Spec

/-! Recover both addresses from the caller's stack frame. The
count write is separated from the lock and the byte returned to
replace_cur_entry, so the active guard remains held. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Count
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {a record dst pte va pa : PAddr}
    {n : BitVec 16}

variable {d k : Nat} {limit q : PAddr} {m : Memory}

theorem parentRoom (room : Cursor.Room d) (lower : 304 ≤ d) :
    Cursor.Room (Replace.depth d) := by
  obtain ⟨_,_⟩ := room
  unfold Replace.depth
  constructor <;> omega

theorem fromSetup {i : Nat} {l : Page} (p : Plan b) (room : Cursor.Room d)
    (post : Setup.Post s t a d l pte i) (frame : Slot.Frame b a)
    (count : Word t.mem (Slot.pa b a 0) 2 n) (vacant : pte &&& 1 = 0 := by decide) :
    Ready b t a (Setup.parent d + 24) (Setup.parent d + 8) pte n := by
  have slot := Invoke.single (parentRoom room post.lower) post.space 8
  refine ⟨post.entryPtr,post.result,by rw [post.present]; decide,post.descriptor,
    ?_,vacant,frame,count,slot.ok,slot.space,.inl ?_⟩
  · rw [BitVec.add_assoc]
    exact post.record.pte
  have pos : (physical (Setup.parent d + 8)).toNat =
      initStackPA.toNat + (Replace.depth d + 8) := slot.offset
  have low := Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
  have upper := (parentRoom room post.lower).upper
  omega

theorem Post.keep {value : BitVec (8*k)} (h : Post b s t a dst n)
    (word : Word s.mem q k value) (out : apart (physical dst) 1 q k)
    (sep : apart (Slot.pa b a 0) 2 q k) : Word t.mem q k value := by
  obtain ⟨_,ret,node⟩ := h.edits
  exact node.keep (ret.keep word out) sep

theorem Post.space (h : Post b s t a dst n) (old : Walk.StackSpace s.mem) :
    Walk.StackSpace t.mem := by
  obtain ⟨_,ret,node⟩ := h.edits
  exact fun ok => node.has (ret.has (old ok))

theorem keepLockAt {l : BitVec 8} {m' : Memory} (p : Plan b) (preserved : Cursor.Lock.HeldAt b m a l)
    (node : Writes m m' (Slot.pa b a 0) 2) : Cursor.Lock.HeldAt b m' a l := by
  obtain ⟨z,clear,lock⟩ := preserved.locked
  have offset (i : Nat) (hi : i < 8) :=
    Slot.fieldNat (i := i) (preserved.frame.paAligned p 0 (by decide)) hi
  exact ⟨preserved.frame,node.keep preserved.alive (.inl (Nat.le_of_eq (offset 2 (by decide)).symm)),
    node.keep preserved.level (.inl (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _)
      (Nat.le_of_eq (offset 3 (by decide)).symm))),
    z,clear,node.keep lock (.inl (by rw [Cursor.Lock.fieldAt p preserved.frame]; omega))⟩

theorem keepLock {m' : Memory} (p : Plan b) (preserved : Cursor.Lock.Held b m a limit)
    (node : Writes m m' (Slot.pa b a 0) 2) : Cursor.Lock.Held b m' a limit :=
  (keepLockAt p preserved.toHeldAt node).toHeld

theorem Post.held (h : Post b s t a dst n) (p : Plan b) (old : Cursor.Lock.Held b s.mem a limit)
    (low : (physical dst).toNat + 1 ≤ initStackPA.toNat + initStackSize) :
    Cursor.Lock.Held b t.mem a limit := by
  obtain ⟨_,ret,node⟩ := h.edits
  exact keepLock p (old.keep p ret low) node

end M0.Runtime.Kspace.Table.DirectMap.PTE.Count
