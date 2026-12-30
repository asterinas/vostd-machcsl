import M0.Runtime.Kspace.Pool.Choose.Spec
import M0.Runtime.Kspace.Pool.Fallback.Proof
import M0.Runtime.Kspace.Pool.GlobalSearch.Proof
import M0.Runtime.Kspace.Pool.GlobalReturn.Link
import M0.Runtime.Kspace.Pool.Remove.Head
import M0.Runtime.Kspace.Pool.Remove.Preserve

/-! Recover the saved frame and the selected bucket from actual loads
and stores. The found and exhausted cases expose different memory facts. -/
namespace M0.Runtime.Kspace.Pool.Choose
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open GlobalSearch (selected)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {m : Lists.Model} {req : Nat} {x s t : State} {r : RegMap}

theorem ready (p : Plan b) (h : Fallback.Ready b m req x)
    (bytes : x.regs.get 8 = Buddy.size req) (post : Fallback.Post m req x s) :
    ∃ r, Ready b m req s r ∧ (∀ k ∈ [2,3,8,9,18,19,20,21,22,23,24,25,26,27],
      r.get k = x.regs.get k) := by
  obtain ⟨u,v,lock,call,search⟩ := post.trace
  obtain ⟨w,g,f⟩ := call.trace
  have keeps : ∀ k ∈ ([2,3,8,9,18,19,20,21,22,23,24,25,26,27] : List (BitVec 5)),
      w.regs.get k = x.regs.get k := by
    intro k hit
    have ok : ∀ j ∈ ([2,3,8,9,18,19,20,21,22,23,24,25,26,27] : List (BitVec 5)),
        j ∉ [1,10,11] ∧ j ∉ [10,11,12,13] := by decide +kernel
    exact (g.keeps _ (ok k hit).1).trans (lock.keeps _ (ok k hit).2)
  exact ⟨w.regs,⟨h.small,post.args.2.1.trans h.order,post.args.1,post.selected,
    post.stored p h.stored,GlobalReturn.ready g f search.toPreserved,
    (keeps 9 (by decide)).trans h.order,(keeps 8 (by decide)).trans bytes⟩,keeps⟩

theorem Ready.remove (h : Ready b m req s r) (small : selected m req < 32)
    {a xs} (head : m.heads (selected m req) = a :: xs) :
    Remove.Ready b s req (selected m req) a xs (m.tag (selected m req)) :=
  Remove.fromStored h.stored h.order (h.chosen small) h.set
    (GlobalSearch.selected_spec m h.small).lower small head

namespace Post
variable (step : Post b m req s r t) (p : Plan b) (h : Ready b m req s r)
include step p h

theorem early {a n v} (old : Word s.mem a n v)
    (below : a.toNat + n ≤ buddyListsPA.toNat := by decide +kernel) : Word t.mem a n v := by
  cases step with
  | hit small head detach => exact detach.early p (h.remove small head) old below
  | empty _ ret call => rw [call.mem,ret.mem]; exact old

theorem total {v} (old : Word s.mem Buddy.totalPA 8 v) : Word t.mem Buddy.totalPA 8 v := by
  cases step with
  | hit small head detach => exact detach.amount p (h.remove small head) old
  | empty _ ret call => rw [call.mem,ret.mem]; exact old

end Post
end M0.Runtime.Kspace.Pool.Choose
