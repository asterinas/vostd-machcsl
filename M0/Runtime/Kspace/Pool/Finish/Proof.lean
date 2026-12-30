import M0.Runtime.Kspace.Pool.Finish.Debit
import M0.Runtime.Kspace.Pool.Finish.Drop
import M0.Runtime.FrameAllocator.PushFront.Layout

/-! Separate the counter and the selected descriptor from the stack
and vtable. Describe the writes in execution order, including the
intermediate zero reference count observed by the drop routine. -/
namespace M0.Runtime.Kspace.Pool.Finish.At
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Detach (Target)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {s t : State} {a sp total base : PAddr} {req : Nat} {split : Bool}

theorem beforeSlot {k j : Nat} (p : Plan b) (tbl : Insertion.Table base k)
    (frame : Slot.Frame b a) (valid : j < 8) :
    (Insertion.totalPA base k).toNat + 8 ≤ (Slot.pa b a j).toNat := by
  rw [tbl.last]
  apply Nat.le_trans _ (frame.afterDataAt p j valid)
  have low := tbl.below
  unfold Insertion.bytes at low
  omega

theorem beforeTotal {k : Nat} (tbl : Insertion.Table base k) (l : Drop.Layout sp) :
    (Drop.base sp).toNat + 40 ≤ (Insertion.totalPA base k).toNat := by
  rw [tbl.last]
  exact Nat.le_trans l.below (Nat.le_trans tbl.above (Nat.le_add_right _ _))

variable (src : Target) (tbl : Insertion.Table base (cap src)) (safe : Safe base (cap src))
include tbl safe

theorem dropReady (p : Plan b) (h : Ready b s split req a sp total base (cap src)) :
    Drop.Ready b (called src b s req a total base) a sp (exitPC src) := by
  have l := PushFront.layout p h.frame h.small
  have count := Writes.store s.mem (Insertion.totalPA base (cap src)) 8 (total - Buddy.size req)
  have ref := Writes.store (debited src s req a total base).mem (Slot.pa b a 5) 8 0
  refine ⟨h.spAt,?_,rfl,h.frame,?_,?_,?_,h.layout,?_⟩
  · change jumpPc (exitPC src) = exitPC src
    cases src <;> decide +kernel
  · exact same (count.has ⟨_,h.ref⟩) 0
  · exact ref.keep (count.keep h.table (.inl (beforeSlot p tbl h.frame (by decide)))) (l.cells 5 6)
  · intro _ hit
    exact ref.has (count.has (h.space hit))
  exact Drop.Dispatch.keep (Drop.Dispatch.keep h.dispatch count safe.1 safe.2) ref (.inr (Nat.le_trans (by decide +kernel) (h.frame.afterData p)))
      (.inr (Nat.le_trans (by decide +kernel) (h.frame.afterData p)))

theorem postOf (p : Plan b) (h : Ready b s split req a sp total base (cap src))
    (post : Drop.Post b (called src b s req a total base) t a sp) : Post b s t req a sp total base (cap src) := by
  obtain ⟨m,edit,mem⟩ := post.writes
  have up := beforeSlot (j := 5) p tbl h.frame (by decide)
  have count := Writes.store s.mem (Insertion.totalPA base (cap src)) 8 (total - Buddy.size req)
  have ref := Writes.store (debited src s req a total base).mem (Slot.pa b a 5) 8 0
  have final : Writes m t.mem (Slot.pa b a 5) 8 := mem.symm ▸ Writes.store m _ _ (-1)
  refine ⟨post.keeps 19 (by decide),(post.keeps 2 (by decide)).trans h.spAt,
    post.keeps 3 (by decide),?_,?_,post.unused,?_,
    count.toShape.trans (ref.toShape.trans (edit.toShape.trans final.toShape)),?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    obtain ⟨q1,q10,q11,q12,q13,q19⟩ := hi
    rw [post.keeps i (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨q10,q11,q12,q13⟩)]
    simp only [called,cleared,debited,shifted,loaded,chosen,State.set,RegMap.get,
      RegMap.set,ite_eq_right q1,ite_eq_right q10,ite_eq_right q11,ite_eq_right q12,
      ite_eq_right q19]
  · exact final.keep (edit.keep (ref.keep (same ⟨_,h.amount⟩ (total - Buddy.size req))
      (.inr up)) (.inl (beforeTotal tbl h.layout))) (.inr up)
  · exact final.keep (edit.keep (dropReady src tbl safe p h).table
      (.inl (Drop.before h.layout p h.frame 6 (by decide))))
        ((PushFront.layout p h.frame h.small).cells 5 6)
  intro q n x old lo desc stack
  exact final.keep (edit.keep (ref.keep (count.keep old lo) desc) stack) desc

end M0.Runtime.Kspace.Pool.Finish.At
