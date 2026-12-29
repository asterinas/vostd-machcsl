import M0.Runtime.FrameAllocator.Account.Spec
import M0.Runtime.FrameAllocator.Add.Link
import M0.Runtime.FrameAllocator.Split.Link
import M0.Runtime.FrameAllocator.Begin.Spec

namespace M0.Runtime.FrameAllocator.Account
open MachCSL LeanRV64D M0.Early M0.Mapped Format Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {q s t : State} {lo hi : PAddr}

namespace Post

section
variable {fresh : Bool} (h : Post img q s t lo hi fresh)
include h

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,back,unlock,dispatch,add,splitStep,order,call⟩ := h.trace
  apply Shape.trans _ call.writes.toShape
  rw [order.mem]
  obtain ⟨_,push,count⟩ := add.trace
  rw [dispatch.mem] at push
  exact (((back.writes.toShape.trans unlock.writes.toShape).trans push.toShape).trans count.toShape).trans splitStep.writes.toShape

theorem keep {a k x} (old : Report.Word s.mem a k x)
    (stack : apart initStackPA initStackSize a k := by decide +kernel)
    (serial : apart Rust.serialPA 4 a k := by decide +kernel)
    (counter : apart Feed.counter 8 a k := by decide +kernel)
    (lock : apart (buddyPA+8) 4 a k := by decide +kernel) : Report.Word t.mem a k x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,back,unlock,dispatch,add,splitStep,order,call⟩ := h.trace
  have part {p : PAddr} {len : Nat}
      (inside : initStackPA.toNat ≤ p.toNat ∧ p.toNat + len ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
      apart p len a k := by unfold apart at *; omega
  apply call.writes.keep _ lock
  rw [order.mem]
  apply splitStep.writes.keep _ part
  apply add.keep _ part counter
  rw [dispatch.mem]
  exact unlock.writes.keep (back.writes.keep old part) serial

theorem classified {b : BootConfig} {c : Pools.Cursors} (p : Plan b) (frames : Mark.Classified b c s.mem) :
    Mark.Classified b c t.mem := by
  have edit : Writes s.mem t.mem 0 Input.Tail.apPA.toNat := by
    refine ⟨h.shape,?_⟩
    intro a k v old outside
    have zero : (0 : PAddr).toNat = 0 := rfl
    have s : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
    have l : Rust.serialPA.toNat + 4 ≤ Input.Tail.apPA.toNat := by decide +kernel
    have c : Feed.counter.toNat + 8 ≤ Input.Tail.apPA.toNat := by decide +kernel
    have b : (buddyPA+8).toNat + 4 ≤ Input.Tail.apPA.toNat := by decide +kernel
    refine h.keep old ?_ ?_ ?_ ?_ <;> unfold apart at * <;> omega
  exact frames.keep p edit (by decide +kernel)

theorem unlocked : Report.Word t.mem Rust.serialPA 4 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,unlock,dispatch,add,splitStep,order,call⟩ := h.trace
  apply call.writes.keep _ (by decide +kernel)
  rw [order.mem]
  apply splitStep.writes.keep _ (by decide +kernel)
  apply add.keep
  rw [dispatch.mem]
  exact unlock.serial

theorem counted : ∃ old, Report.Word s.mem Feed.counter 8 old ∧
    Report.Word t.mem Feed.counter 8 (hi - lo + old) := by
  obtain ⟨_,_,_,_,_,_,_,g,feed,log,back,unlock,dispatch,add,splitStep,order,call⟩ := h.trace
  obtain ⟨old,before,after⟩ := add.count
  rw [dispatch.mem] at before
  obtain ⟨x,hx⟩ := log.footprint.has (g.log feed).count
  have alive := unlock.writes.keep (back.writes.keep hx (by decide +kernel)) (by decide +kernel)
  have eq : x = old := congrArg Prod.fst (Option.some.inj (alive.symm.trans before))
  refine ⟨old,eq ▸ hx,call.writes.keep ?_ (by decide +kernel)⟩
  rw [order.mem]
  exact splitStep.writes.keep after (by decide +kernel)

theorem ready : Insert.Ready t lo (Buddy.order lo (hi-lo)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,call⟩ := h.trace
  exact call.ready

theorem locked : Report.Word t.mem (buddyPA+8) 4 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,call⟩ := h.trace
  exact call.locked

end

variable (h : Post img q s t lo hi)
include h

theorem empty : Buddy.Empty t.mem := by
  obtain ⟨_,_,_,_,_,_,_,g,feed,log,back,unlock,dispatch,add,splitStep,order,call⟩ := h.trace
  have done := Release.done log back.toReturned unlock
  apply call.empty
  rw [order.mem]
  apply splitStep.pool
  apply add.pool
  rw [dispatch.mem]
  exact (done.globals (g.log feed)).pool

theorem listId : Report.Word t.mem listIdPA 8 1 := by
  obtain ⟨_,_,_,_,_,_,_,g,feed,log,_,_,_,_,_,_,_⟩ := h.trace
  apply h.keep
  exact log.footprint.keep (g.log feed).listId (by decide +kernel) (by decide +kernel)

end Post

end M0.Runtime.FrameAllocator.Account
