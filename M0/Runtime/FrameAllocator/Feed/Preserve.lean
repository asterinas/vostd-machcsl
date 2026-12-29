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
    have before : initStackPA.toNat + initStackSize ≤ buddyPA.toNat := by decide +kernel
    intro hit
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit
    unfold Buddy.inside at here
    omega
  apply released.writes.keep (M0.Runtime.Format.Console.offStack old miss)
  have full : apart Unlock.lockByte 1 buddyPA buddySize := by decide +kernel
  unfold apart at full ⊢
  unfold Buddy.inside at here
  omega

theorem Globals.snapshot (h : Globals img origin.mem) (p : Plan b)
    (done : Descriptor.Done b origin xs s) (writes : Slot.Retained s.mem v.mem) :
    Globals img v.mem := by
  apply h.transport
  intro a k x old safe
  obtain ⟨lo,hi,preempt,lock,tracking⟩ := safe
  have before {p : PAddr} {len : Nat}
      (top : p.toNat + len ≤ initRoPA.toNat := by decide +kernel) :
      apart p len a k := .inl (Nat.le_trans top lo)
  have after {p : PAddr} {len : Nat}
      (bottom : (Logger.logPA+24).toNat + 1 ≤ p.toNat := by decide +kernel) :
      apart p len a k := .inr (Nat.le_trans hi bottom)
  refine writes.outside (Borrow.preserved p done old ?_) ⟨before,preempt,lock,tracking,after⟩
  have endAt : (Logger.logPA+24).toNat + 1 < Input.Tail.apPA.toNat := by decide +kernel
  exact ⟨⟨Nat.le_trans hi (Nat.le_of_lt endAt),by omega⟩,before,after,after,after,after⟩

theorem Globals.collect (h : Globals img v.mem) (p : Plan b)
    (collect : Inventory.Completed b c v t) (mark : Mark.Loop.Complete b c t out) :
    Globals img out.mem := by
  obtain ⟨_,step,completed⟩ := mark.trace
  apply h.transport
  intro a k x old safe
  have before {p : PAddr} {len : Nat}
      (top : p.toNat + len ≤ initRoPA.toNat := by decide +kernel) :
      apart p len a k := .inl (Nat.le_trans top safe.1)
  have hi : a.toNat + k ≤ Input.Tail.apPA.toNat := Nat.le_trans safe.2.1 (by decide +kernel)
  have inventory := collect.keep old ⟨before,before,before,hi,before⟩
  have marked := step.preserved.keep inventory before before before hi
  exact completed.keep p marked before before before hi

theorem Globals.metadata (h : Globals img origin.mem) (p : Plan b)
    (done : Descriptor.Done b origin xs s) (writes : Slot.Retained s.mem v.mem)
    (collect : Inventory.Completed b c v t) (mark : Mark.Loop.Complete b c t out) :
    Globals img out.mem :=
  (h.snapshot p done writes).collect p collect mark

end M0.Runtime.FrameAllocator.Feed
