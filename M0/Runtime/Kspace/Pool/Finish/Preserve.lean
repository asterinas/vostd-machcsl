import M0.Runtime.Kspace.Pool.Finish.Proof
import M0.Runtime.Kspace.Pool.Detach.Global

/-! The only descriptor write at this stage targets the reference
count of the selected head. Its list tag and all other descriptors,
including those of the remaining free blocks, are preserved. -/
namespace M0.Runtime.Kspace.Pool.Finish.Post
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {s t : State} {a sp total base : PAddr} {capacity : Nat} {req : Nat} {split : Bool}
    (post : Post b s t req a sp total base capacity) (p : Plan b) (h : Ready b s split req a sp total base capacity)

include post p h

theorem early {q n x} (old : Word s.mem q n x)
    (stack : apart (Drop.base sp) 40 q n := by decide +kernel)
    (below : q.toNat + n ≤ (Insertion.totalPA base capacity).toNat := by decide +kernel)
    (tbl : Insertion.Table base capacity := by exact Detach.globalTable) : Word t.mem q n x :=
  post.keep old (.inr below)
    (.inr (Nat.le_trans below (Nat.le_trans (Nat.le_add_right _ 8) (At.beforeSlot p tbl h.frame (by decide))))) stack

theorem descriptor {u : PAddr} (frame : Slot.Frame b u) {i : Nat} {x : PAddr}
    (old : Word s.mem (Slot.pa b u i) 8 x) (hi : i < 8)
    (diff : a ≠ u ∨ i ≠ 5)
    (tbl : Insertion.Table base capacity := by exact Detach.globalTable) : Word t.mem (Slot.pa b u i) 8 x := by
  refine post.keep old (.inl (At.beforeSlot p tbl frame hi)) ?_
    (.inl (Drop.before h.layout p frame i hi))
  by_cases eq : a = u
  · subst u
    exact (PushFront.layout p frame h.small).cells 5 i (by decide) hi
      (Ne.symm (diff.resolve_left (fun e => e rfl)))
  have sep := PushFront.distinct p h.frame frame eq i hi
  have position := (PushFront.layout p h.frame h.small).position 5
  unfold apart at sep ⊢
  omega

theorem unaffectedAt {u : PAddr} (frame : Slot.Frame b u) (diff : a ≠ u)
    (tbl : Insertion.Table base capacity := by exact Detach.globalTable) :
    Lists.Copy b s.mem t.mem u :=
  fun old hi => post.descriptor p h frame old hi (.inl diff) tbl

omit post h p in
theorem unaffected (done : Post b s t req a sp total) (p : Plan b)
    (ready : Ready b s split req a sp total) {u : PAddr} (frame : Slot.Frame b u) (diff : a ≠ u) :
    Lists.Copy b s.mem t.mem u :=
  done.unaffectedAt p ready frame diff Detach.globalTable

end M0.Runtime.Kspace.Pool.Finish.Post
