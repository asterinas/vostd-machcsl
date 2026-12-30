import M0.Runtime.Kspace.Pool.Finish.Buckets
import M0.Runtime.Kspace.Pool.Divide.Spec

/-! Success at the selected order and the residual left half after
a split both debit the local aggregate. Neither modifies the global
headers, list membership or free-byte total. -/
namespace M0.Runtime.Kspace.Pool
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t : State} {a sp base : PAddr} {req k cap : Nat}
    {g l : Model} {split : Bool}

theorem Divide.Post.finish (post : Divide.Post b s t a sp req k l base cap)
    (layout : Finish.Drop.Layout sp) (dispatch : Finish.Dispatch t.mem) :
    Finish.Ready b t true req a sp (Split.distribute a req k l).amount base cap :=
  ⟨post.bound,post.spAt,post.requested,post.cursor,
    ⟨post.address,post.layout.save,post.saved⟩,post.interior.frame,post.stored.amount,
    post.owned.ref,post.owned.vtable,post.space,layout,dispatch⟩

theorem Finish.Post.storedLocal (done : Finish.Post b s t req a sp l.amount base 18)
    (p : Plan b) (tbl : Insertion.Table base 18)
    (h : Finish.Ready b s split req a sp l.amount base 18)
    (old : Local.Stored b s.mem base g l) (tag : Word s.mem (Slot.pa b a 7) 8 0)
    (sep : apart (physical base) (Insertion.bytes 18) buddyListsPA buddyListBytes := by decide +kernel) :
    Local.Stored b t.mem base g (Stock.debit l req) := by
  have keep {q x : PAddr} (word : Word s.mem q 8 x)
      (bounds : buddyListsPA.toNat ≤ q.toNat ∧ q.toNat+8 ≤ buddyListsPA.toNat+buddyListBytes) :
      Word t.mem q 8 x := by
    refine done.keep word ?_
      (.inr (Nat.le_trans bounds.2
        (Nat.le_trans (by decide +kernel) (h.frame.afterDataAt p 5 (by decide)))))
      (.inl (Nat.le_trans h.layout.below (Nat.le_trans (by decide +kernel) bounds.1)))
    rw [apart,tbl.last]
    unfold apart Insertion.bytes at sep
    omega
  have debit := done.buckets p tbl h rfl old.toBuckets tag
  refine ⟨old.globalLive,debit.live,old.shared,old.shared.symm ▸ debit.source,old.distinct,
    keep old.globalAmount (by decide +kernel),debit.amount,?_,debit.bucket,?_⟩
  · intro i small
    refine (old.globalBucket i small).transport (fun word ok =>
      keep word (Lists.fieldBounds small ok)) ?_
    intro z hit frame
    exact done.unaffectedAt p h frame (fun eq => old.globalAbsent tag small (eq.symm ▸ hit)) tbl
  intro z f off far
  exact done.descriptor p h f (old.outside f off far) (by decide) (.inr (by decide)) tbl

end M0.Runtime.Kspace.Pool
