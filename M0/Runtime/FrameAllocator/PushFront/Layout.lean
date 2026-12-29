import M0.Runtime.FrameAllocator.PushFront.Spec

/-! Keep the writable list fields, total, ID counter and the
translated frame descriptor separate. The list and descriptor
indices may both vary. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

structure Layout (b : BootConfig) (lo : PAddr) (k : Nat) : Prop where
  counter : ListId.counter.toNat+8 ≤ (slot k).toNat
  below : (slot k).toNat+32 ≤ totalPA.toNat
  location (off : PAddr) (ok : off ∈ [0,8,16,24] := by decide) :
    (field k off).toNat = (slot k).toNat+off.toNat
  upper : totalPA.toNat+8 ≤ (Slot.pa b lo 0).toNat
  position (i : Nat) (hi : i < 8 := by decide) :
    (Slot.pa b lo i).toNat = (Slot.pa b lo 0).toNat + i*8

variable {b : BootConfig} {lo : PAddr} {k : Nat}

theorem lower (small : k < 32) :
    buddyListsPA.toNat ≤ (slot k).toNat ∧ (slot k).toNat + 32 ≤ totalPA.toNat :=
  (by decide +kernel : ∀ i : Fin 32,
    buddyListsPA.toNat ≤ (slot i.val).toNat ∧ (slot i.val).toNat+32 ≤ totalPA.toNat) ⟨k,small⟩

theorem layout (p : Plan b) (frame : Slot.Frame b lo) (small : k < 32) : Layout b lo k := by
  obtain ⟨low,high⟩ := lower small
  refine ⟨Nat.le_trans (by decide +kernel) low,high,?_,
    Nat.le_trans (by decide +kernel) (frame.afterDataAt p 0 (by decide)),?_⟩
  · intro off ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    have each : ∀ i : Fin 32, ∀ j : Fin 4,
        let v := BitVec.ofNat 64 (8*j.val)
        (field i.val v).toNat = (slot i.val).toNat+v.toNat := by decide +kernel
    rcases ok with rfl | rfl | rfl | rfl
    · exact each ⟨k,small⟩ 0
    · exact each ⟨k,small⟩ 1
    · exact each ⟨k,small⟩ 2
    · exact each ⟨k,small⟩ 3
  intro j hj
  rw [frame.pa_eq p j hj,frame.pa_eq p 0 (by decide)]
  omega

/-- A store anywhere in a descriptor is disjoint from every field
of any different page's descriptor. -/
theorem distinct {a : PAddr} (p : Plan b) (frame : Slot.Frame b lo) (other : Slot.Frame b a)
    (diff : lo ≠ a) (j : Nat) (hj : j < 8 := by decide) :
    apart (Slot.pa b lo 0) 64 (Slot.pa b a j) 8 := by
  have neq : lo.toNat ≠ a.toNat := fun h => diff (BitVec.eq_of_toNat_eq h)
  have l := (frame.position p).1
  have r := (other.position p).1
  rw [apart,frame.pa_eq p 0 (by decide),other.pa_eq p j hj]
  omega

namespace Layout

variable (h : Layout b lo k)
include h

theorem fieldBound (off : PAddr) (ok : off ∈ [0,8,16,24] := by decide) :
    (slot k).toNat ≤ (field k off).toNat ∧ (field k off).toNat+8 ≤ (slot k).toNat + 32 := by
  have atMost : off.toNat ≤ 24 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl | rfl | rfl <;> decide
  rw [h.location off ok]
  omega

theorem pair (x y : PAddr) (left : x ∈ [0,8,16,24] := by decide)
    (right : y ∈ [0,8,16,24] := by decide)
    (sep : apart x 8 y 8 := by decide) : apart (field k x) 8 (field k y) 8 := by
  rw [apart,h.location x left,h.location y right]
  unfold apart at sep
  omega

theorem cells (i j : Nat) (hi : i < 8 := by decide) (hj : j < 8 := by decide)
    (ne : i ≠ j := by decide) : apart (Slot.pa b lo i) 8 (Slot.pa b lo j) 8 := by
  rw [apart,h.position i hi,h.position j hj]
  omega

theorem before (off : PAddr) (i : Nat) (ok : off ∈ [0,8,16,24] := by decide) (hi : i < 8 := by decide) :
    (field k off).toNat + 8 ≤ (Slot.pa b lo i).toNat := by
  have upper := h.upper
  have low := (h.fieldBound off ok).2
  have bound := h.below
  rw [h.position i hi]
  omega

theorem afterCounter (off : PAddr) (ok : off ∈ [0,8,16,24] := by decide) :
    ListId.counter.toNat+8 ≤ (field k off).toNat :=
  Nat.le_trans h.counter (h.fieldBound off ok).1

theorem beforeTotal (off : PAddr) (ok : off ∈ [0,8,16,24] := by decide) :
    (field k off).toNat+8 ≤ totalPA.toNat :=
  Nat.le_trans (h.fieldBound off ok).2 h.below

theorem upperAt (i : Nat) (hi : i < 8 := by decide) :
    totalPA.toNat+8 ≤ (Slot.pa b lo i).toNat := by
  have base := h.upper
  rw [h.position i hi]
  omega

end Layout

theorem savedBelow {m n : Memory} {r : RegMap}
    (copy : ∀ {a v}, Word m a 8 v → a.toNat+8 ≤ ListId.counter.toNat → Word n a 8 v)
    (old : Callee.Frame.Saved 192 Insert.sp r m) : Callee.Frame.Saved 192 Insert.sp r n := by
  have below : (Callee.Frame.slots 192).all (fun c =>
      decide ((physical (Insert.sp+c.2.signExtend 64)).toNat+8 ≤ ListId.counter.toNat)) =
      true := by decide +kernel
  intro item mem
  have w := old item mem
  exact ⟨w.1,copy w.2 (of_decide_eq_true (List.all_eq_true.mp below item mem))⟩

theorem Effect.early {m n : Memory} (l : Layout b lo k) (change : Effect b lo k m n)
    {p len v} (word : Word m p len v) (bound : p.toNat+len ≤ ListId.counter.toNat) :
    Word n p len v := by
  have c := l.counter
  have above := l.below
  have top := l.upper
  exact change.keep word (.inr bound) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))

theorem Effect.saved {r : RegMap} {m n : Memory} (l : Layout b lo k) (change : Effect b lo k m n)
    (old : Callee.Frame.Saved 192 Insert.sp r m) : Callee.Frame.Saved 192 Insert.sp r n :=
  savedBelow (fun w => change.early l w) old
end M0.Runtime.FrameAllocator.PushFront
