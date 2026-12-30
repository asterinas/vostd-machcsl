import M0.Runtime.Kspace.Pool.Split.Member
import M0.Runtime.Kspace.Pool.Divide.Spec

/-! Splitting preserves every unrelated descriptor, including nodes
belonging to another pool. The single-pool invariant that nonmembers
are unlinked follows by restricting this fact to zero tags. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)
open Split (right distribute distributed)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m : Model} {a sp y base : PAddr} {req i k cap : Nat} {s t : State}

namespace Post
variable (post : Post b s t a sp req k m base cap) (p : Plan b)
    (h : Ready b s a sp req k m base cap)
include post p h

theorem copy (frame : Slot.Frame b y) (diff : a ≠ y)
    (away : ∀ i, req ≤ i → i < k → right a i ≠ y) : Lists.Copy b s.mem t.mem y := by
  intro j x old hj
  have high := frame.afterDataAt p j hj
  have below := h.layout.below
  have sep := PushFront.distinct p h.interior.frame frame diff j hj
  have pos := (PushFront.layout p h.interior.frame h.bound).position 2
  refine post.effect.keep old
    (.inl (Nat.le_trans below (Nat.le_trans (by decide +kernel) high)))
    (by unfold apart at sep ⊢; omega)
    (.inl (Nat.le_trans (by decide +kernel) high)) ?_ ?_
  · intro i _ hi
    have pos := h.table.headerAt i (Nat.lt_trans hi h.small)
    have size := h.table.below
    have lt := h.small
    unfold Insertion.bytes at size
    exact .inl (by omega)
  intro i lo hi
  exact PushFront.distinct p (h.interior.half h.bound hi).frame frame (away i lo hi) j hj

theorem outside (frame : Slot.Frame b y) (clear : Word s.mem (Slot.pa b y 7) 8 0)
    (out : ∀ i, i < cap → y ∉ (distribute a req k m).heads i) :
    Word t.mem (Slot.pa b y 7) 8 0 := by
  by_cases eq : a = y
  · subst y; exact post.owned.tag
  refine post.copy p h frame eq ?_ clear (by decide)
  intro i lo hi same
  exact out i (Nat.lt_trans hi h.small) (same ▸ distributed a m lo hi)

end Post
end M0.Runtime.Kspace.Pool.Divide
