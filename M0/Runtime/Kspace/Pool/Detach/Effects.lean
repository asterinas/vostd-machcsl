import M0.Runtime.Kspace.Pool.Detach.Layout

/-! Verify the values written by the six stores. The selected block
remains live until the caller drops its metadata. The list ID stays
assigned even when removal leaves a bucket empty. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field totalPA)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}
    {m : Memory}

theorem backHas (h : Ready b s req k a xs id base cap) : Has s.mem (backPA b k xs base) 8 := by
  cases xs with
  | nil => exact ⟨_,h.bucket.tail⟩
  | cons y ys => exact ⟨_,h.bucket.chain.2.1.second⟩

theorem afterRepair {q x} (l : Bounds b k a xs base cap) (old : Word (repair base b k xs m) q 8 x)
    (low : apart (Slot.pa b a 0) 16 q 8) (size : apart (field base k 16) 8 q 8)
    (tag : apart (Slot.pa b a 7) 8 q 8) :
    Word (detach base b k a xs m) q 8 x :=
  other (other ((PushFront.linksEdit l.here _).keep old low) size (BitVec.ofNat 64 xs.length)) tag 0

theorem backWord (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Word (detach base b k a xs s.mem) (backPA b k xs base) 8 0 := by
  have bound := l.field 16 (by decide)
  have low := l.back 0 (by decide)
  have upper := l.back 1 (by decide)
  have pos := l.here.position 1
  have tail := l.back 7 (by decide)
  refine afterRepair l (same ((backHas h).put _ _ _) _ ) ?_ ?_ ?_
  all_goals unfold apart at *; omega

theorem headerWord (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Word (detach base b k a xs s.mem) (field base k 0) 8 (Lists.front xs) :=
  afterRepair l (other (same ⟨_,h.bucket.head⟩ _) (l.field 0 (by decide)) 0)
    (.inr (l.before 0 0)) (l.pair 16 0) (.inr (l.before 0 7))

theorem tailWord (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap)
    (p : Plan b) : Word (detach base b k a xs s.mem) (field base k 8) 8 (Lists.back xs) := by
  cases xs with
  | nil => exact backWord l h
  | cons y ys =>
    exact (effect l _).keep h.bucket.tail (l.pair 0 8) (.inr (before p h.table h.small h.bucket.chain.2.1.frame 8 1))
      (.inr (l.before 8 0)) (l.pair 16 8) (.inr (l.before 8 7))

theorem lengthWord (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Word (detach base b k a xs s.mem) (field base k 16) 8 (BitVec.ofNat 64 xs.length) :=
  other (same ⟨_,lengthAt l h⟩ _) (.inr (l.before 16 7)) _

theorem labelWord (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Word (detach base b k a xs s.mem) (field base k 24) 8 id :=
  (effect l _).keep h.bucket.label (l.pair 0 24) (l.field 24 (by decide))
    (.inr (l.before 24 0)) (l.pair 16 24) (.inr (l.before 24 7))

theorem detached (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Enlist.Owned b (detach base b k a xs s.mem) a k := by
  have node := h.bucket.chain.1
  have shape := repairShape base b k xs s.mem
  have prior : Has (unlink base b k a xs s.mem) (Slot.pa b a 7) 8 :=
    (unlinkShape l _).has ⟨_,node.tag⟩
  have finish {i : Nat} (hi : i < 7) (old : Word (unlink base b k a xs s.mem) (Slot.pa b a i) 8 0) :
      Word (detach base b k a xs s.mem) (Slot.pa b a i) 8 0 :=
    other (other old (.inl (l.before 16 i (by decide) (by omega))) (BitVec.ofNat 64 xs.length))
      (l.here.cells 7 i (by decide) (by omega) (by omega)) 0
  have keep {i x} (lo : 2 ≤ i) (hi : i < 7) (old : Word s.mem (Slot.pa b a i) 8 x) :
      Word (detach base b k a xs s.mem) (Slot.pa b a i) 8 x := by
    have pos := l.here.position i (by omega)
    exact (effect l _).keep old (.inl (l.before 0 i (by decide) (by omega)))
      (l.back i (by omega)) (.inl (by omega)) (.inl (l.before 16 i (by decide) (by omega)))
      (l.here.cells 7 i (by decide) (by omega) (by omega))
  exact ⟨finish (by decide) (other (same (shape.has ⟨_,node.first⟩) _) (l.here.cells 1 0) 0),
    finish (by decide) (same ((shape.has ⟨_,node.second⟩).put _ _ _) _),
    keep (by decide) (by decide) node.order,same (prior.put _ _ _) _,
    keep (by decide) (by decide) node.ref,keep (by decide) (by decide) node.vtable⟩

end M0.Runtime.Kspace.Pool.Detach
