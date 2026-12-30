import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Spec
import M0.Runtime.FrameAllocator.PushFront.Layout

/-! Byte separation for the lock exchange, the parent's descriptor
slot and the recursive stack frame. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Root
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Replenish.Cycle (Output RootPage)
open Start (Slice)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {b : BootConfig} {a z q : PAddr} {pool : FreeRAM} {out : Output}
    {page : RootPage b a pool out} {r : Slice} {d i n : Nat}
    {s t u v w : State} {j k : Fin 256} {m m' : Memory}

theorem Ready.room (h : Ready s u d r page) : Start.Room (d-128) := by
  obtain ⟨al,_,hi⟩ := h.start.room
  have := h.depth
  exact ⟨by omega,by omega,by omega⟩

theorem frame (page : RootPage b a pool out) (j : Fin 256) :
    Slot.Frame b (page.child j) := (page.pages.page _ (page.member j)).2

theorem fieldNat (p : Plan b) (f : Slot.Frame b z) :
    (field b z).toNat = (Slot.pa b z 0).toNat + 4 :=
  Slot.fieldNat (i := 4) (f.paAligned p 0 (by decide)) (by decide)

theorem stackBelow : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel

theorem Away.stack (p : Plan b) (h : Ready s u d r page)
    (pos : initStackPA.toNat + (d-128) ≤ q.toNat)
    (different : initStackPA.toNat + (d-128+24) ≤ q.toNat ∨
      q.toNat+n ≤ initStackPA.toNat + (d-128+16))
    (high : q.toNat+n ≤ initStackPA.toNat + initStackSize) :
    Away b d (page.child j) q n := by
  have off : (physical (Start.sp d + 16)).toNat =
      initStackPA.toNat + (d-128+16) := (h.start.room.slot 16).2
  have top := h.room.beginAt
  have lower := (frame page j).afterDataAt p 0 (by decide)
  have endStack := stackBelow
  refine ⟨.inr ?_,?_,.inl (by omega)⟩
  · rw [fieldNat p (frame page j)]
    omega
  · unfold apart
    omega

theorem Away.metadata (h : Ready s u d r page)
    (above : Input.Tail.apPA.toNat ≤ q.toNat)
    (sep : apart (field b (page.child j)) 4 q n) :
    Away b d (page.child j) q n := by
  have off : (physical (Start.sp d + 16)).toNat =
      initStackPA.toNat + (d-128+16) := (h.start.room.slot 16).2
  have top := h.room.beginAt
  have endStack := stackBelow
  have := h.start.room.upper
  have := h.depth
  exact ⟨sep,.inl (by omega),.inl (by omega)⟩

theorem Away.other (p : Plan b) (h : Ready s u d r page)
    (f : Slot.Frame b z) (diff : page.child j ≠ z)
    (low : (Slot.pa b z 0).toNat ≤ q.toNat) (hi : q.toNat+n ≤ (Slot.pa b z 0).toNat+8) :
    Away b d (page.child j) q n := by
  apply Away.metadata h (Nat.le_trans (f.afterDataAt p 0 (by decide)) low)
  have sep := PushFront.distinct p (frame page j) f diff 0
  unfold apart at *
  rw [fieldNat p (frame page j)]
  omega

theorem Away.sibling (p : Plan b) (h : Ready s u d r page) (diff : j ≠ k) :
    Away b d (page.child j) (field b (page.child k)) 4 := by
  apply Away.other p h (frame page k) (fun eq => diff (page.unique eq))
  · rw [fieldNat p (frame page k)]
    omega
  · rw [fieldNat p (frame page k)]

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
