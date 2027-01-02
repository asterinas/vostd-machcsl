import M0.Runtime.Kspace.Pool.LocalInsert.Selected
import M0.Runtime.FrameAllocator.Lists.Copy

/-! Frame the global allocator, unselected local buckets and all
unlinked descriptor payloads through the local insertion. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Insertion
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {s t : State} {base sp lo a : PAddr} {k : Nat} {g l : Model} {n : Memory}

theorem Ready.endBound (h : Ready b s base sp lo k g l) :
    (totalPA base 18).toNat + 8 ≤ Input.Tail.apPA.toNat := by
  rw [h.table.last]
  exact h.table.below

namespace Effect
variable (e : Effect b s.mem n base sp lo k (l.heads k)) (p : Plan b)
    (h : Ready b s base sp lo k g l)
include e p h

theorem descriptor (f : Slot.Frame b a) (diff : lo ≠ a) (away : a ∉ l.heads k) :
    Lists.Copy b s.mem n a := by
  intro j x w ok
  have high := f.afterDataAt p j ok
  have early : initRoPA.toNat ≤ (Slot.pa b a j).toNat :=
    Nat.le_trans (by decide +kernel) high
  have top := Nat.le_trans h.endBound high
  refine e.keep w (.inl (Nat.le_trans h.stack.below early))
    (.inl (Nat.le_trans h.stack.scratch early)) (.inl (Nat.le_trans (by decide +kernel) high))
    (.inl (Nat.le_trans h.headBounds.2 (Nat.le_trans (Nat.le_add_right _ 8) top)))
    (.inl top) (PushFront.distinct p h.frame f diff j ok) ?_
  intro y hit
  obtain ⟨mem,frame⟩ := h.oldHead hit
  exact Splice.slotApart p frame f (fun eq => away (eq ▸ mem)) 1 j (by decide) ok

theorem data {q len x} (w : Word s.mem q len x)
    (low : (first sp).toNat + 104 ≤ q.toNat) (hi : q.toNat + len ≤ Input.Tail.apPA.toNat)
    (counter : apart ListId.counter 8 q len) (head : apart (header base k) 32 q len)
    (sum : apart (totalPA base 18) 8 q len) : Word n q len x := by
  have start := h.stack.start
  refine e.keep w (.inl low) (.inl (by omega))
    counter head sum (.inr (Nat.le_trans hi (h.frame.afterDataAt p 0 (by decide)))) ?_
  intro y hit
  exact .inr (Nat.le_trans hi ((h.oldHead hit).2.afterDataAt p 1 (by decide)))

theorem external {q len x} (w : Word s.mem q len x)
    (other : apart (physical base) (Insertion.bytes 18) q len)
    (low : (first sp).toNat + 104 ≤ q.toNat := by exact Nat.le_trans h.stack.below (by decide +kernel))
    (hi : q.toNat + len ≤ Input.Tail.apPA.toNat := by decide +kernel)
    (counter : apart ListId.counter 8 q len := by decide +kernel) : Word n q len x := by
  have bound := h.headBounds
  rw [h.table.last] at bound
  unfold apart Insertion.bytes at other
  exact e.data p h w low hi counter (by unfold apart; omega) (by rw [apart,h.table.last]; omega)

theorem global {q x} (w : Word s.mem q 8 x)
    (bound : buddyListsPA.toNat ≤ q.toNat ∧ q.toNat+8 ≤ buddyListsPA.toNat + buddyListBytes) :
    Word n q 8 x := by
  have sep := h.separate
  unfold apart at sep
  have between : ListId.counter.toNat+8 ≤ buddyListsPA.toNat := by decide +kernel
  exact e.external p h w (by unfold apart; omega) (Nat.le_trans h.stack.below
    (Nat.le_trans (by decide +kernel) bound.1))
    (Nat.le_trans bound.2 (by decide +kernel)) (.inl (Nat.le_trans between bound.1))

theorem pub : Track.Published (Track.region b) n := by
  have sep := h.track
  have before : trackingStartPA.toNat = trackingPA.toNat+8 := by decide +kernel
  unfold apart at sep
  exact ⟨e.external p h h.pub.beginAt (by unfold apart; omega),
    e.external p h h.pub.endAt (by unfold apart; omega)⟩

theorem other {j : Nat} (small : j < 18) (diff : k ≠ j) :
    Bucket b n base j (l.tag j) (l.heads j) := by
  apply (h.stored.localBucket j small).transport
  · intro off x w ok
    have bound := h.table.bounds small off ok
    have sep := h.table.counter
    unfold apart Insertion.bytes at sep
    refine e.data p h w (Nat.le_trans h.stack.below (Nat.le_trans h.table.above bound.1))
      (Nat.le_trans bound.2 (Nat.le_trans (Nat.le_add_right _ 8) h.endBound)) ?_
      (h.table.different h.small small diff off ok) (.inr bound.2)
    rw [h.table.last] at bound
    unfold apart
    omega
  intro x hit frame
  exact e.descriptor p h frame
    (fun eq => h.stored.absent h.released.unlinked small (eq.symm ▸ hit))
    (fun mem => diff (h.stored.disjoint h.small small mem hit))

theorem globalBucket (j : Nat) (small : j < 32) :
    Lists.Bucket b n j (g.tag j) (g.heads j) := by
  apply (h.stored.globalBucket j small).transport
  · intro off x w ok
    exact e.global p h w (Lists.fieldBounds small ok)
  intro x hit frame
  exact e.descriptor p h frame
    (fun eq => h.stored.globalAbsent h.released.unlinked small (eq.symm ▸ hit))
    (fun mem => h.stored.separate small h.small hit mem)

theorem stored (count : Word n ListId.counter 8 (Local.advance g l k).source)
    (amount : Word n (totalPA base 18) 8 (l.amount+Buddy.size k))
    (newBucket : Bucket b n base k (Local.label l k) (lo::l.heads k)) :
    Local.Stored b n base (Local.advance g l k) (Local.credit l lo k) := by
  refine h.stored.update h.small ?_ count (e.global p h h.stored.globalAmount (by decide +kernel))
    amount newBucket (fun j diff => e.other p h j diff) (e.globalBucket p h)
    (fun frame ne other w => e.descriptor p h frame ne other w (by decide))
  intro zero
  have room := h.room zero
  omega

end Effect

theorem Post.cell (out : Post b s t base sp lo k g l) (p : Plan b)
    (h : Ready b s base sp lo k g l) (f : Slot.Frame b a) (diff : lo ≠ a)
    (old : Slot.Cell b s.mem a) : Slot.Cell b t.mem a :=
  Lists.Copy.cell (out.effect.descriptor p h f diff (h.stored.absent
    (old.side 7 (by decide) (by decide) (by decide)) h.small)) old

theorem Post.released (out : Post b s t base sp lo k g l) (p : Plan b)
    (h : Ready b s base sp lo k g l) (f : Slot.Frame b a) (diff : lo ≠ a)
    (old : Released b s.mem a) : Released b t.mem a :=
  old.keep out.effect.toShape (out.effect.descriptor p h f diff
    (h.stored.absent old.unlinked h.small))

end M0.Runtime.Kspace.Pool.LocalInsert
