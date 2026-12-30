import M0.Runtime.Kspace.Pool.Divide.Outside
import M0.Runtime.Kspace.Pool.Transfer.Global.Model

/-! Synchronize the source of IDs after splitting in the local pool.
An ID freshly chosen for a skipped order cannot equal any ID already
held by the shared pool. A global node cannot be a newly formed head
because interior descriptors have tag zero. -/
namespace M0.Runtime.Kspace.Pool.Divide.Post
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (distribute retained)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t : State} {a sp base : PAddr} {req k cap : Nat}
    {g l : Model} (post : Post b s t a sp req k l base cap)
    (p : Plan b) (h : Ready b s a sp req k l base cap)
include post p h

theorem early {q len x} (old : Word s.mem q len x)
    (stack : apart (Split.spill sp) 24 q len)
    (counter : apart ListId.counter 8 q len)
    (table : apart (physical base) (Insertion.bytes cap) q len)
    (low : q.toNat+len ≤ Input.Tail.apPA.toNat) : Word t.mem q len x := by
  refine post.effect.keep old stack
    (.inr (Nat.le_trans low (h.interior.frame.afterDataAt p 2 (by decide)))) counter ?_ ?_
  · intro i _ hi
    rw [apart,h.table.headerAt i (Nat.lt_trans hi h.small)]
    unfold apart Insertion.bytes at table
    have bound := h.small
    omega
  intro i _ hi
  exact .inr (Nat.le_trans low ((h.interior.half h.bound hi).frame.afterDataAt p 0 (by decide)))

omit post p h in
theorem storedLocal (step : Post b s t a sp req k l base 18)
    (plan : Plan b) (ready : Ready b s a sp req k l base 18)
    (old : Local.Stored b s.mem base g l)
    (sep : apart (physical base) (Insertion.bytes 18) buddyListsPA buddyListBytes := by decide +kernel) :
    Local.Stored b t.mem base {g with source := (distribute a req k l).source}
      (distribute a req k l) := by
  have keep {q x : PAddr} (word : Word s.mem q 8 x)
      (bounds : buddyListsPA.toNat ≤ q.toNat ∧ q.toNat+8 ≤ buddyListsPA.toNat+buddyListBytes) :
      Word t.mem q 8 x := by
    have ids : apart ListId.counter 8 buddyListsPA buddyListBytes := by decide +kernel
    exact step.early plan ready word
      (.inl (Nat.le_trans ready.layout.below (Nat.le_trans (by decide +kernel) bounds.1)))
      (by unfold apart at ids ⊢; omega) (by unfold apart at sep ⊢; omega)
      (Nat.le_trans bounds.2 (by decide +kernel))
  have change := Transfer.Global.Advanced.distribute (m := l) (k := k) (req := req) a ready.room
  have inc := change.monotone
  have shared : g.source.toNat ≤ (distribute a req k l).source.toNat := by
    rw [old.shared]; exact inc
  refine ⟨old.globalLive.advance shared,step.stored.live,rfl,step.stored.source,?_,
    keep old.globalAmount (by decide +kernel),step.stored.amount,?_,step.stored.bucket,?_⟩
  · intro i j hi hj nz
    change g.tag i ≠ _
    rcases change.labels j with same | fresh
    · rw [same]; exact old.distinct i j hi hj nz
    have bound := old.globalLive.below i hi
    rw [old.shared] at bound
    intro eq
    rw [← eq] at fresh
    omega
  · intro i small
    refine (old.globalBucket i small).transport (fun word ok =>
      keep word (Lists.fieldBounds small ok)) ?_
    intro z hit frame
    refine step.copy plan ready frame
      (fun eq => old.globalAbsent ready.owned.tag small (eq.symm ▸ hit)) ?_
    intro j _ hj eq
    have zero := (ready.interior.rightCell ready.bound hj).side.zero 7
    exact old.globalAbsent zero small (eq.symm ▸ hit)
  intro z f off far
  exact step.outside plan ready f
    (old.outside f off fun i hi hit => far i hi (retained _ _ _ hit)) far

end M0.Runtime.Kspace.Pool.Divide.Post
