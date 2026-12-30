import M0.Runtime.Kspace.Pool.Detach.Spec
import M0.Runtime.FrameAllocator.PushFront.Layout

/-! The side on which the bucket lives does not affect separation.
Only the first remaining node can have a changed descriptor word. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field offsets totalPA Table)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t : State} {req k cap : Nat} {a id base : PAddr}
    {xs : List PAddr} {n : Memory}

theorem Ready.bound (h : Ready b s req k a xs id base cap) : k < 32 :=
  Nat.lt_of_lt_of_le h.small h.table.capacityOK

theorem before {u : PAddr} (p : Plan b) (tbl : Table base cap) (hi : k < cap)
    (f : Slot.Frame b u) (off : PAddr) (i : Nat) (ok : off ∈ offsets := by decide)
    (valid : i < 8 := by decide) :
    (field base k off).toNat + 8 ≤ (Slot.pa b u i).toNat := by
  have bd := (tbl.bounds hi off ok).2
  rw [tbl.last] at bd
  have upper := tbl.below
  unfold Insertion.bytes at upper
  have high := f.afterDataAt p i valid
  omega

theorem descriptor (p : Plan b) (h : Ready b s req k a xs id base cap)
    (change : Effect b k a xs s.mem n base) {u : PAddr} (frame : Slot.Frame b u)
    (diff : a ≠ u) {j : Nat} {x : PAddr} (w : Word s.mem (Slot.pa b u j) 8 x)
    (hi : j < 8) (away : ∀ y ys, xs = y :: ys → y ≠ u ∨ j ≠ 1) :
    Word n (Slot.pa b u j) 8 x := by
  have head := h.bucket.chain.1.frame
  have disj := PushFront.distinct p head frame diff j hi
  have tag := (PushFront.layout p head h.bound).position 7
  have back : apart (backPA b k xs base) 8 (Slot.pa b u j) 8 := by
    cases xs with
    | nil => exact .inl (before p h.table h.small frame 8 j (by decide) hi)
    | cons y ys =>
      by_cases same : y = u
      · subst y
        exact (PushFront.layout p frame h.bound).cells 1 j (by decide) hi
          (Ne.symm ((away u ys rfl).resolve_left (fun ne => ne rfl)))
      have succFrame := h.bucket.chain.2.1.frame
      have sep := PushFront.distinct p succFrame frame same j hi
      have pos := (PushFront.layout p succFrame h.bound).position 1
      unfold apart at sep ⊢
      rw [backPA]
      omega
  refine change.keep w (.inl (before p h.table h.small frame 0 j (by decide) hi)) back ?_
    (.inl (before p h.table h.small frame 16 j (by decide) hi)) ?_
  all_goals unfold apart at disj ⊢; omega

namespace Post
variable (post : Post b s t req k a xs id base) (p : Plan b) (h : Ready b s req k a xs id base cap)
include post p h

theorem keep {q len v} (old : Word s.mem q len v)
    (sep : apart (physical base) (32*cap) q len)
    (low : q.toNat + len ≤ Input.Tail.apPA.toNat) : Word t.mem q len v := by
  have fieldSep (off : PAddr) (ok : off ∈ offsets := by decide) :
      apart (field base k off) 8 q len := by
    have limits := h.table.bounds h.small off ok
    rw [h.table.last] at limits
    unfold apart at sep ⊢
    omega
  refine post.effect.keep old (fieldSep 0) ?_
    (.inr (Nat.le_trans low (post.frame.afterDataAt p 0 (by decide)))) (fieldSep 16)
    (.inr (Nat.le_trans low (post.frame.afterDataAt p 7 (by decide))))
  cases xs with
  | nil => exact fieldSep 8
  | cons y ys => exact .inr (Nat.le_trans low (h.bucket.chain.2.1.frame.afterDataAt p 1 (by decide)))

theorem shared {q len v} (old : Word s.mem q len v)
    (sep : apart (physical base) (Insertion.bytes cap) q len)
    (low : q.toNat + len ≤ Input.Tail.apPA.toNat) : Word t.mem q len v :=
  post.keep p h old (by unfold apart Insertion.bytes at sep; unfold apart; omega) low

theorem amount {v} (old : Word s.mem (totalPA base cap) 8 v) :
    Word t.mem (totalPA base cap) 8 v :=
  post.keep p h old (.inl (Nat.le_of_eq h.table.last.symm))
    (by rw [h.table.last]; exact h.table.below)

theorem source {v} (old : Word s.mem ListId.counter 8 v) : Word t.mem ListId.counter 8 v :=
  post.shared p h old (by have := h.table.counter; unfold apart at *; omega) (by decide +kernel)

theorem header {j : Nat} (small : j < cap) (diff : k ≠ j) {off x : PAddr}
    (old : Word s.mem (field base j off) 8 x) (ok : off ∈ offsets := by decide) :
    Word t.mem (field base j off) 8 x := by
  have sep := h.table.different h.small small diff off ok
  have copy (v : PAddr) (hv : v ∈ offsets := by decide) :
      apart (field base k v) 8 (field base j off) 8 := by
    have slot := h.table.slot h.small v hv
    unfold apart at sep ⊢
    omega
  refine post.effect.keep old (copy 0) ?_ (.inr (before p h.table small post.frame off 0 ok))
    (copy 16) (.inr (before p h.table small post.frame off 7 ok))
  cases xs with
  | nil => exact copy 8
  | cons y ys => exact .inr (before p h.table small h.bucket.chain.2.1.frame off 1 ok)

theorem otherAt {j tag ys} (small : j < cap) (diff : k ≠ j)
    (bucket : Insertion.Bucket b s.mem base j tag ys) (disjoint : ∀ y ∈ ys, y ∉ a :: xs) :
    Insertion.Bucket b t.mem base j tag ys := by
  refine bucket.transport (fun w ok => post.header p h small diff w ok) ?_
  intro y hit frame i x old hi
  have off := disjoint y hit
  have neq : a ≠ y := fun eq => off (by simp [eq])
  refine descriptor p h post.effect frame neq old hi ?_
  intro z zs eq
  exact .inl (fun e => off (by simp [eq,e]))

theorem outside {u : PAddr} (frame : Slot.Frame b u) (diff : a ≠ u)
    {j : Nat} {v : PAddr} (old : Word s.mem (Slot.pa b u j) 8 v)
    (hi : j < 8 := by decide) (slot : j ≠ 1 := by decide) :
    Word t.mem (Slot.pa b u j) 8 v :=
  descriptor p h post.effect frame diff old hi (fun _ _ _ => .inr slot)

theorem unaffected {u : PAddr} (frame : Slot.Frame b u) (diff : a ≠ u)
    (away : u ∉ xs) : Lists.Copy b s.mem t.mem u :=
  fun old hi => descriptor p h post.effect frame diff old hi fun _ _ eq =>
    .inl (fun e => away (by simp [eq,e]))

end Post
end M0.Runtime.Kspace.Pool.Detach
