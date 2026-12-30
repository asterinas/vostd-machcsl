import M0.Runtime.Kspace.Table.Cursor.Approach.Lock
import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Away

/-! The cursor keeps the acquired descriptor. DFS may set lock
bytes of its children, whose metadata slots are all disjoint from
the retained slot. No assumption about untouched padding is needed. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m n : Memory} {a limit q : PAddr}
    {s t u v : State} {x : BitVec 32} {d k : Nat}

structure Held (b : BootConfig) (m : Memory) (a limit : PAddr) : Prop where
  frame : Slot.Frame b a
  alive : Word m (Slot.pa b a 0 + 2) 1 0
  level : Word m (Slot.pa b a 0 + 3) 1 (byteLevel limit)
  locked : ∃ z : BitVec 32, z &&& 255 = 0 ∧ Word m (field b a) 4 (z ^^^ 1)

theorem Post.held (h : Post b s t a limit x d) (p : Plan b) (ready : Ready b s a limit x d) :
    Held b t.mem a limit := by
  obtain ⟨mid,write,save⟩ := h.edits
  have offset := fieldAt p ready.frame
  have endStack := Nat.le_trans ready.saved Dfs.Root.stackBelow
  have start := ready.frame.afterDataAt p 0 (by decide)
  have keep (i : Nat) (hi : i < 4) {value : BitVec 8}
      (word : Word s.mem (Slot.pa b a 0 + BitVec.ofNat 64 i) 1 value) :
      Word t.mem (Slot.pa b a 0 + BitVec.ofNat 64 i) 1 value := by
    have pos := Slot.fieldNat (i := i) (ready.frame.paAligned p 0 (by decide)) (by omega)
    exact save.keep (write.keep word (.inr (by omega))) (.inl (by omega))
  exact ⟨ready.frame,keep 2 (by decide) ready.alive,keep 3 (by decide) ready.level,
    x,ready.clear,h.lock⟩

theorem Held.transfer (h : Held b m a limit) (p : Plan b)
    (preserve : ∀ {addr width value}, Word m addr width value →
      (Slot.pa b a 0).toNat ≤ addr.toNat →
      addr.toNat + width ≤ (Slot.pa b a 0).toNat + 8 → Word n addr width value) :
    Held b n a limit := by
  obtain ⟨z,clear,locked⟩ := h.locked
  have pos (i : Nat) (hi : i < 8) := Slot.fieldNat (i := i) (h.frame.paAligned p 0 (by decide)) hi
  have two : (Slot.pa b a 0 + 2).toNat = (Slot.pa b a 0).toNat + 2 := pos 2 (by decide)
  have three : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 := pos 3 (by decide)
  have four := fieldAt p h.frame
  exact ⟨h.frame,preserve h.alive (by omega) (by omega),preserve h.level (by omega) (by omega),
    z,clear,preserve locked (by omega) (by omega)⟩

theorem Held.keep (h : Held b m a limit) (p : Plan b) (edit : Writes m n q k)
    (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Held b n a limit := by
  apply h.transfer p
  intro addr width value word lo _
  exact edit.keep word (.inl (Nat.le_trans low (Nat.le_trans Dfs.Root.stackBelow
    (Nat.le_trans (h.frame.afterDataAt p 0 (by decide)) lo))))

theorem Held.root {r : Dfs.Start.Slice} {pool : FreeRAM}
    {out : Replenish.Cycle.Output} {page : Replenish.Cycle.RootPage b a pool out}
    (h : Held b m a limit) (p : Plan b) (room : Dfs.Start.Room d) (depth : 256 ≤ d)
    (trace : Dfs.Root.Trace m n d r page k) : Held b n a limit := by
  have off : (physical (Dfs.Start.sp d + 16)).toNat =
      initStackPA.toNat + (d-128+16) := (room.slot 16).2
  obtain ⟨al,_,hi⟩ := room
  have inner : Dfs.Start.Room (d-128) := ⟨by omega,by omega,by omega⟩
  have endChild := inner.beginAt
  have after := Nat.le_trans Dfs.Root.stackBelow (h.frame.afterDataAt p 0 (by decide))
  apply h.transfer p
  intro addr width value word low upper
  apply trace.keep word
  intro j _
  refine ⟨?_,.inl (by omega),.inl (by omega)⟩
  have diff : page.child j ≠ a := (page.pages.page _ (page.member j)).1.1
  have sep := PushFront.distinct p (Dfs.Root.frame page j) h.frame diff 0
  rw [apart,Dfs.Root.fieldNat p (Dfs.Root.frame page j)]
  unfold apart at sep
  omega

end M0.Runtime.Kspace.Table.Cursor.Lock
