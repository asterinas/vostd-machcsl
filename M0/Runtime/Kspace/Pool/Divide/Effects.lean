import M0.Runtime.Kspace.Pool.Divide.Round

/-! The frame rule for one iteration, including the exact order
word assigned to the left half. -/
namespace M0.Runtime.Kspace.Pool.Divide.Round.Trace
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)
open Report (Word)
open Identity (assign Assigned identity successor)
open Insertion (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s u v : State} {a sp : PAddr} {req i : Nat} {model : Model}
    (h : Trace b s u v a sp req i model base cap)
include h

theorem shape (p : Plan b) : Shape s.mem (result base b v a i model).mem :=
  (((Shape.put _ _ _ _).trans h.located.writes.toShape).trans h.claimed.writes.toShape).trans
    (Publish.effect (h.layout p) (h.assigned p)).toShape

theorem final (p : Plan b) {q len x} (w : Word (lower b s.mem a i) q len x)
    (stack : apart (physical (dst sp)) 16 q len) (counter : apart ListId.counter 8 q len)
    (header : apart (Insertion.header base i) 32 q len) (desc : apart (Slot.pa b (right a i) 0) 64 q len) :
    Word (result base b v a i model).mem q len x :=
  (Publish.effect (h.layout p) (h.assigned p)).keep
    ((h.claimed.writes.widen (Nat.le_refl _) (show _ + 56 ≤ _ + 64 by omega)).keep
      (h.located.writes.keep w stack) desc) counter header desc

theorem keep (p : Plan b) {q len x} (w : Word s.mem q len x)
    (stack : apart (physical (dst sp)) 16 q len) (rank : apart (Slot.pa b a 2) 8 q len)
    (counter : apart ListId.counter 8 q len) (header : apart (Insertion.header base i) 32 q len)
    (desc : apart (Slot.pa b (right a i) 0) 64 q len) :
    Word (result base b v a i model).mem q len x :=
  h.final p (other w rank _) stack counter header desc

theorem effect (p : Plan b) : Effect b a sp i (i+1) s.mem (result base b v a i model).mem base := by
  refine ⟨h.shape p,?_⟩
  intro q len x w stack rank counter header desc
  have start := h.start.layout.start
  exact h.keep p w (by unfold apart at stack ⊢; omega) rank counter
    (header i (Nat.le_refl _) (Nat.lt_succ_self _)) (desc i (Nat.le_refl _) (Nat.lt_succ_self _))

theorem saved (p : Plan b) :
    Word (result base b v a i model).mem (spill sp) 8 base := by
  have start := h.start.layout.start
  have limit := h.start.layout.below
  have bound : initRoPA.toNat ≤ ListId.counter.toNat := by decide +kernel
  have high : ListId.counter.toNat ≤ Input.Tail.apPA.toNat := by decide +kernel
  have frame := h.frame.afterDataAt p 0 (by decide)
  have here := h.start.interior.frame.afterDataAt p 2 (by decide)
  have table := h.start.table.above
  have header := h.start.table.headerAt i h.small
  exact h.keep p h.start.saved (.inr (by omega)) (.inr (by omega)) (.inr (by omega))
    (.inr (by omega)) (.inr (by omega))

theorem globals (p : Plan b) {q len x} (w : Word s.mem q len x)
    (header : apart (Insertion.header base i) 32 q len)
    (counter : apart ListId.counter 8 q len := by decide +kernel)
    (lo : initRoPA.toNat ≤ q.toNat := by decide +kernel)
    (hi : q.toNat + len ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Word (result base b v a i model).mem q len x := by
  have left := h.start.interior.frame.afterDataAt p 2 (by decide)
  have right := h.frame.afterDataAt p 0 (by decide)
  have low := h.start.layout.above
  exact h.keep p w (.inl (Nat.le_trans low lo))
    (.inr (Nat.le_trans hi left)) counter header (.inr (Nat.le_trans hi right))

theorem published (p : Plan b) :
    Track.Published (Track.region b) (result base b v a i model).mem := by
  have sep := h.start.track
  have before : trackingStartPA.toNat = trackingPA.toNat+8 := by decide +kernel
  have header := h.start.table.headerAt i h.small
  have small := h.small
  unfold apart Insertion.bytes at sep
  exact ⟨h.globals p h.start.pub.beginAt (by unfold apart; omega),
    h.globals p h.start.pub.endAt (by unfold apart; omega)⟩

theorem total (p : Plan b) :
    Word (result base b v a i model).mem (totalPA base cap) 8 model.amount := by
  have above := h.start.table.above
  have below := h.start.table.below
  have last := h.start.table.last
  have sep := h.start.table.counter
  unfold apart at sep
  unfold Insertion.bytes at below sep
  exact h.globals p h.start.stored.amount (.inl (h.layout p).below)
    (by unfold apart; omega) (by omega) (by omega)

theorem fieldAt (p : Plan b) {j : Nat} (small : j < cap) (diff : i ≠ j)
    {off x} (w : Word s.mem (field base j off) 8 x) (ok : off ∈ [0,8,16,24]) :
    Word (result base b v a i model).mem (field base j off) 8 x := by
  have bounds := h.start.table.bounds small off ok
  have below := h.start.table.below
  unfold Insertion.bytes at below
  rw [h.start.table.last] at bounds
  exact h.globals p w (h.start.table.different h.small small diff off ok)
    (Or.symm (h.start.table.counterField small off ok))
    (Nat.le_trans h.start.table.above bounds.1) (by omega)

end M0.Runtime.Kspace.Pool.Divide.Round.Trace
