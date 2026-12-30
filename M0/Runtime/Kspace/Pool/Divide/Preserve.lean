import M0.Runtime.Kspace.Pool.Divide.Effects

/-! Retain the detached left descriptor with its reduced order.
Only this descriptor and the newly linked right descriptor can have
changed, so every remaining interior page is still available. -/
namespace M0.Runtime.Kspace.Pool.Divide.Round.Trace
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (grow Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)
open Report (Word)
open Identity (assign Assigned identity successor)
open Insertion (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s u v : State} {a sp : PAddr} {req i : Nat} {model : Model}
    (h : Trace b s u v a sp req i model base cap)
include h

theorem desc (p : Plan b) {y : PAddr} {j : Nat} {x}
    (frame : Slot.Frame b y) (diff : right a i ≠ y)
    (w : Word (lower b s.mem a i) (Slot.pa b y j) 8 x) (hj : j < 8 := by decide) :
    Word (result base b v a i model).mem (Slot.pa b y j) 8 x := by
  have high := frame.afterDataAt p j hj
  have lo := h.start.layout.above
  have bound : (totalPA base cap).toNat ≤ Input.Tail.apPA.toNat := by
    have upper := h.start.table.below
    rw [h.start.table.last]
    unfold Insertion.bytes at upper
    omega
  exact h.final p w (.inl (Nat.le_trans lo (Nat.le_trans (by decide +kernel) high)))
    (.inl (Nat.le_trans (by decide +kernel) high))
    (.inl (Nat.le_trans (h.layout p).below (Nat.le_trans bound high)))
    (PushFront.distinct p h.frame frame diff j hj)

theorem copy (p : Plan b) {y : PAddr} (frame : Slot.Frame b y)
    (left : a ≠ y) (diff : right a i ≠ y) :
    Lists.Copy b s.mem (result base b v a i model).mem y := by
  intro j x w hj
  have away := PushFront.distinct p h.start.interior.frame frame left j hj
  have pos := h.start.interior.frame.pa_eq p 2 (by decide)
  have zero := h.start.interior.frame.pa_eq p 0 (by decide)
  exact h.desc p frame diff (other w (by unfold apart at away ⊢; omega) _) hj

theorem owned (p : Plan b) :
    Enlist.Owned b (result base b v a i model).mem a i := by
  have frame := h.start.interior.frame
  have diff := Ne.symm (h.start.interior.right_ne h.start.bound (Nat.lt_succ_self _))
  have old := h.start.owned
  exact ⟨h.desc p frame diff (other old.first (Enlist.apartSlots p frame 2 0) _),
    h.desc p frame diff (other old.second (Enlist.apartSlots p frame 2 1) _),
    h.desc p frame diff (same ⟨_,old.order⟩ _),
    h.desc p frame diff (other old.tag (Enlist.apartSlots p frame 2 7) _),
    h.desc p frame diff (other old.ref (Enlist.apartSlots p frame 2 5) _),
    h.desc p frame diff (other old.vtable (Enlist.apartSlots p frame 2 6) _)⟩

theorem interior (p : Plan b) :
    Interior b (result base b v a i model).mem a i := by
  refine ⟨h.start.interior.smaller (Nat.le_succ i),?_⟩
  intro y f low high
  have diff : right a i ≠ y := by
    intro eq
    have addr := h.start.interior.right_nat h.start.bound (Nat.lt_succ_self _)
    rw [eq] at addr
    omega
  have left : a ≠ y := fun eq => Nat.ne_of_lt low (congrArg BitVec.toNat eq)
  exact Lists.Copy.cell (h.copy p f left diff) (h.start.interior.free f low
    (Nat.lt_trans high (Nat.add_lt_add_left (grow (Nat.lt_succ_self i)) _)))

theorem stored (p : Plan b) :
    Detach.Buckets b (result base b v a i model).mem (update model a i) base cap := by
  have stored := h.start.stored
  have safe := h.safe
  refine stored.insert (fun _ => by omega) rfl (h.count p) (h.total p) ?_ ?_
  · rw [h.empty]; exact h.bucket p
  · intro j small diff
    apply (stored.bucket j small).transport (fun w ok => h.fieldAt p small diff w ok)
    intro y hit f
    have free := h.start.interior.rightCell h.start.bound (Nat.lt_succ_self _)
    have left : a ≠ y := by
      intro eq; subst y; exact stored.absent h.start.owned.tag j small hit
    have new : right a i ≠ y := by
      intro eq; subst y; exact stored.free free j small hit
    exact fun {_ _} w ok => h.copy p f left new w ok

theorem data (p : Plan b) :
    Data b (result base b v a i model).mem a req i (update model a i) base cap := by
  refine ⟨h.interior p,h.owned p,h.stored p,h.start.table,h.start.track,
    h.published p,fun ok => (h.shape p).has (h.start.space ok),
    h.small,?_,?_⟩
  · intro j left right
    simp only [update,Stock.insert,ite_eq_right (Nat.ne_of_gt right)]
    exact h.start.skipped j left (Nat.lt_succ_of_lt right)
  have room := h.start.room
  have le := h.le
  simp only [update,Stock.insert]
  split
  · rw [BitVec.toNat_add,show (1 : PAddr).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  omega

end M0.Runtime.Kspace.Pool.Divide.Round.Trace
