import M0.Runtime.Kspace.Pool.Remove.Head
import M0.Runtime.Kspace.Pool.Detach.Global

/-! The total byte counter is not debited until the success epilogue.
All other orders are represented exactly as in the input model, and
the lock and stack slots below the buddy table retain their values. -/
namespace M0.Runtime.Kspace.Pool.Remove
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open PushFront (field slot totalPA)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t : State} {req k : Nat} {a id : PAddr} {xs : List PAddr}

theorem Ready.generic (h : Ready b s req k a xs id) :
    Detach.Ready b s req k a xs id Buddy.set 32 :=
  ⟨h.requested,h.selected,h.set,h.le,h.small,Insertion.Bucket.global_iff.mpr h.bucket,
    Detach.globalTable⟩

namespace Post

theorem generic (post : Post b s t req k a xs id) :
    Detach.Post b s t req k a xs id Buddy.set :=
  ⟨post.requested,post.selected,post.set,post.offset,post.cursor,post.bias,post.shifted,post.address,
    post.minusOne,post.keeps,post.frame,post.aligned,post.owned,
    Insertion.Bucket.global_iff.mpr post.bucket,post.effect.toShape,post.effect.keep⟩

theorem ofGeneric (post : Detach.Post b s t req k a xs id Buddy.set) :
    Post b s t req k a xs id :=
  ⟨post.requested,post.selected,post.set,post.offset,post.cursor,post.bias,post.shifted,post.address,
    post.minusOne,post.keeps,post.frame,post.aligned,post.owned,
    Insertion.Bucket.global_iff.mp post.bucket,post.effect.toShape,post.effect.keep⟩

variable (post : Post b s t req k a xs id) (p : Plan b) (h : Ready b s req k a xs id)

include post p h

theorem early {q len x} (old : Word s.mem q len x)
    (below : q.toNat + len ≤ buddyListsPA.toNat := by decide +kernel) : Word t.mem q len x :=
  post.generic.keep p h.generic old (.inr below) (Nat.le_trans below (by decide +kernel))

theorem amount {v} (old : Word s.mem totalPA 8 v) : Word t.mem totalPA 8 v :=
  post.generic.amount p h.generic old

theorem header {j : Nat} (small : j < 32) (diff : k ≠ j) {off x : PAddr}
    (old : Word s.mem (field j off) 8 x) (ok : off ∈ [0,8,16,24] := by decide) :
    Word t.mem (field j off) 8 x :=
  post.generic.header p h.generic small diff old ok

theorem otherAt {j tag ys} (small : j < 32) (diff : k ≠ j)
    (bucket : Lists.Bucket b s.mem j tag ys) (disjoint : ∀ y ∈ ys, y ∉ a :: xs) :
    Lists.Bucket b t.mem j tag ys :=
  Insertion.Bucket.global_iff.mp (post.generic.otherAt p h.generic small diff
    (Insertion.Bucket.global_iff.mpr bucket) disjoint)

theorem other {model : Lists.Model} (stored : Lists.Stored b s.mem model)
    (head : model.heads k = a :: xs) {j} (small : j < 32) (diff : k ≠ j) :
    Lists.Bucket b t.mem j (model.tag j) (model.heads j) :=
  post.otherAt p h small diff (stored.bucket j small) fun _ hit mem =>
    diff (stored.disjoint h.small small (head.symm ▸ mem) hit)

theorem outside {u : PAddr} (frame : Slot.Frame b u) (diff : a ≠ u)
    {j : Nat} {v : PAddr} (old : Word s.mem (Slot.pa b u j) 8 v)
    (hi : j < 8 := by decide) (slot : j ≠ 1 := by decide) :
    Word t.mem (Slot.pa b u j) 8 v :=
  post.generic.outside p h.generic frame diff old hi slot

theorem unaffected {u : PAddr} (frame : Slot.Frame b u) (diff : a ≠ u)
    (away : u ∉ xs) : Lists.Copy b s.mem t.mem u :=
  post.generic.unaffected p h.generic frame diff away

end Post
end M0.Runtime.Kspace.Pool.Remove
