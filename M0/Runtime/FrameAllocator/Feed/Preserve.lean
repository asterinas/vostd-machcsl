import M0.Runtime.FrameAllocator.Feed.Globals
import M0.Runtime.Metadata.Mark.Loop.Link
import M0.Runtime.Metadata.Inventory.ToRegions
import M0.Runtime.Format.Resume
import M0.Runtime.Format.Unlock.Spec
import Batteries.Tactic.OpenPrivate

/-! Recover global memory from the real boot run. Every range forming
the early mapping, inventory and metadata result is outside the ELF
constants and the few live CPU-local and logger words. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open Format.Console
open Report (Word)
open Node (frame)
open private M0.Runtime.Format.Console.offStack from M0.Runtime.Format.Resume

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {img : Image} {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m rest : Memory}
    {origin s v t out : State} {c : Cursors}

theorem Globals.resume (post : EarlyBootPost b r xs m)
    (ro : ReadOnly img (frame r xs m).mem) (released : Unlock.Post b ys m q rest) :
    Globals img (frame q ys rest).mem := by
  have count : Has (frame r xs m).mem counter 8 :=
    hasInside post.space.data (by unfold View.Interval.inside; decide +kernel)
  obtain ⟨x,word⟩ := count
  refine ⟨?_,released.writes.keep (M0.Runtime.Format.Console.offStack post.flags.level) (by decide +kernel),
    released.writes.keep (M0.Runtime.Format.Console.offStack post.flags.custom) (by decide +kernel),released.serial,
    released.writes.keep (M0.Runtime.Format.Console.offStack post.report.published.1) (by decide +kernel),
    ⟨x,released.writes.keep (M0.Runtime.Format.Console.offStack word) (by decide +kernel)⟩,?_,
    fun _ => released.writes.keep ((post.cells.newStack ys).listId) (by decide +kernel)⟩
  · intro a k hit
    have before : a.toNat+k ≤ initRoPA.toNat + initRoSize := (View.inside_iff.mpr hit).2
    exact released.writes.keep (ro.newStack ys hit) (.inr (Nat.le_trans before (by decide +kernel)))
  apply Buddy.Clear.move (Buddy.initial post.space.sep post.cells)
  intro a k here old
  have miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a k ≠ true := by
    have separate : apart initStackPA initStackSize a k := here.apart
    intro hit
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit
    unfold apart at separate
    have : 0 < k := here.1
    omega
  exact released.writes.keep (M0.Runtime.Format.Console.offStack old miss) here.apart

theorem Globals.snapshot (h : Globals img origin.mem) (p : Plan b)
    (done : Descriptor.Done b origin xs s) (writes : Slot.Retained s.mem v.mem) :
    Globals img v.mem := by
  apply h.transport
  intro a k x old safe
  obtain ⟨lo,hi,below,alloc,preempt,lock,start,tracking⟩ := safe
  have before {p : PAddr} {len : Nat}
      (top : p.toNat + len ≤ initRoPA.toNat := by decide +kernel) :
      apart p len a k := .inl (Nat.le_trans top lo)
  have field {p : PAddr} {len : Nat}
      (inside : Report.alloc.toNat ≤ p.toNat ∧ p.toNat + len ≤ Report.alloc.toNat+64 :=
        by decide +kernel) : apart p len a k := by unfold apart at alloc ⊢; omega
  refine writes.outside (Borrow.preserved p done old ?_) ⟨before,preempt,lock,start,tracking,alloc⟩
  exact ⟨⟨hi,below⟩,before,field,field,field,field⟩

theorem Globals.collect (h : Globals img v.mem) (p : Plan b)
    (collect : Inventory.Completed b c v t) (mark : Mark.Loop.Complete b c t out) :
    Globals img out.mem := by
  obtain ⟨_,step,completed⟩ := mark.trace
  apply h.transport
  intro a k x old safe
  have before {p : PAddr} {len : Nat}
      (top : p.toNat + len ≤ initRoPA.toNat := by decide +kernel) :
      apart p len a k := .inl (Nat.le_trans top safe.1)
  have hi := safe.2.1
  have inventory := collect.keep old ⟨before,before,before,hi,before⟩
  have marked := step.preserved.keep inventory before before before hi
  exact completed.keep p marked before before before hi

theorem Globals.metadata (h : Globals img origin.mem) (p : Plan b)
    (done : Descriptor.Done b origin xs s) (writes : Slot.Retained s.mem v.mem)
    (collect : Inventory.Completed b c v t) (mark : Mark.Loop.Complete b c t out) :
    Globals img out.mem :=
  (h.snapshot p done writes).collect p collect mark

end M0.Runtime.FrameAllocator.Feed
