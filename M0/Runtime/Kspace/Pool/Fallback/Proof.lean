import M0.Runtime.Kspace.Pool.Fallback.Spec
import M0.Runtime.FrameAllocator.Lists.Transport

/-! Separate the four-byte AMO from the two stack writes and the
callee saves. In particular the count proof uses the live list words
after taking the lock and after installing the new stack frame. -/
namespace M0.Runtime.Kspace.Pool.Fallback
open MachCSL M0.Early Allocation Metadata FrameAllocator
open Metadata.Borrow (buddyLockPA)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {b : BootConfig} {model : Lists.Model} {req : Nat} {s t u v : State}

def firstSave := Callee.Frame.first Miss.Frame.frameSize Miss.stack

theorem prepared (p : Plan b) (h : Ready b model req s) (lock : Acquire.Post s u)
    (call : GlobalCall.Post u v Buddy.base Pool.stack) : GlobalSearch.Ready b model req v := by
  obtain ⟨a,g,f⟩ := call.trace
  have order := g.order.trans ((lock.keeps 9 (by decide)).trans h.order)
  have live := h.stored.keep p lock.writes
  have withGuard := live.keep p g.writes
  exact ⟨h.small,f.order.trans order,f.a0.trans g.lists,withGuard.keep p f.writes⟩

namespace Post
variable (h : Post model req s t)
include h

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,_,lock,⟨a,g,f⟩,search⟩ := h.trace
  rw [search.mem]
  exact (lock.writes.toShape.trans g.writes.toShape).trans f.writes.toShape

theorem keep {a n x} (old : Word s.mem a n x)
    (lock : apart buddyLockPA 4 a n := by decide +kernel)
    (guard : apart (physical Pool.stack) 9 a n := by decide +kernel)
    (frame : apart firstSave 104 a n := by decide +kernel) : Word t.mem a n x := by
  obtain ⟨_,_,take,⟨q,g,f⟩,search⟩ := h.trace
  rw [search.mem]
  exact f.writes.keep (g.writes.keep (take.writes.keep old lock) guard) frame

theorem locked : Word t.mem buddyLockPA 4 1 := by
  obtain ⟨_,_,take,⟨q,g,f⟩,search⟩ := h.trace
  rw [search.mem]
  exact f.writes.keep (g.writes.keep take.locked (by decide +kernel)) (by decide +kernel)

theorem guard : Word t.mem (physical Pool.stack) 8 Buddy.lock ∧ Word t.mem Pool.tagPA 1 0 := by
  obtain ⟨_,_,_,⟨q,g,f⟩,search⟩ := h.trace
  rw [search.mem]
  exact ⟨f.writes.keep g.lock (by decide +kernel),f.writes.keep g.tag (by decide +kernel)⟩

theorem stored (p : Plan b) (old : Lists.Stored b s.mem model) : Lists.Stored b t.mem model := by
  obtain ⟨_,_,take,⟨q,g,f⟩,search⟩ := h.trace
  rw [search.mem]
  exact ((old.keep p take.writes).keep p g.writes).keep p f.writes

theorem selected (hit : GlobalSearch.selected model req < 32) :
    t.regs.get 18 = BitVec.ofNat 64 (GlobalSearch.selected model req) := by
  obtain ⟨_,_,_,_,search⟩ := h.trace
  exact search.found hit

theorem args : t.regs.get 10 = Buddy.set ∧ t.regs.get 9 = s.regs.get 9 ∧
    t.regs.get 2 = Miss.stack ∧ t.regs.get 1 = GlobalCall.returnPC := by
  obtain ⟨_,_,take,⟨q,g,f⟩,search⟩ := h.trace
  exact ⟨(search.keeps _ (by decide)).trans (f.a0.trans g.lists),
    (search.keeps _ (by decide)).trans (f.order.trans (g.order.trans (take.keeps _ (by decide)))),
    (search.keeps _ (by decide)).trans f.sp,
    (search.keeps _ (by decide)).trans (f.ra.trans g.ra)⟩

theorem keeps (k : BitVec 5) (ok : k ∉ [1,2,9,10,11,12,13,14,18]) :
    t.regs.get k = s.regs.get k := by
  obtain ⟨_,_,take,⟨q,g,f⟩,search⟩ := h.trace
  refine (search.keeps k ?_).trans ((f.keeps k ?_).trans
    ((g.keeps k ?_).trans (take.keeps k ?_)))
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok ⊢
    grind only

end Post
end M0.Runtime.Kspace.Pool.Fallback
