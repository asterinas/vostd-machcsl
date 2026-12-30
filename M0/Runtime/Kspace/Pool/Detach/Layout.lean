import M0.Runtime.Kspace.Pool.Detach.State
import M0.Runtime.FrameAllocator.PushChunk.Returned
import M0.Runtime.Kspace.Pool.Detach.Preserve

/-! The backlink store is disjoint from the removed head's descriptor.
With a successor this uses distinctness of the list entries. Without
one it follows from the separation of headers and descriptors. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field offsets)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}
    {m n : Memory}

structure Bounds (b : BootConfig) (k : Nat) (a : PAddr) (xs : List PAddr)
    (base : PAddr) (cap : Nat) : Prop where
  here : PushFront.Layout b a k
  back : ∀ i, i < 8 → apart (backPA b k xs base) 8 (Slot.pa b a i) 8
  field : ∀ off, off ∈ [0,16,24] → apart (backPA b k xs base) 8 (field base k off) 8
  before (off : PAddr) (i : Nat) (ok : off ∈ offsets := by decide) (hi : i < 8 := by decide) :
    (Insertion.field base k off).toNat + 8 ≤ (Slot.pa b a i).toNat
  pair (x y : PAddr) (hx : x ∈ offsets := by decide) (hy : y ∈ offsets := by decide)
      (sep : apart x 8 y 8 := by decide) :
    apart (Insertion.field base k x) 8 (Insertion.field base k y) 8

theorem bounds (p : Plan b) (h : Ready b s req k a xs id base cap) :
    Bounds b k a xs base cap := by
  have f := h.bucket.chain.1.frame
  refine ⟨PushFront.layout p f h.bound,?_,?_,
    fun off i ok hi => before p h.table h.small f off i ok hi,
    fun x y hx hy sep => h.table.pair h.small x y hx hy sep⟩
  · intro i hi
    cases xs with
    | nil => exact .inl (before p h.table h.small f 8 i (by decide) hi)
    | cons y ys =>
      have sep : a ≠ y := fun eq => (List.nodup_cons.mp h.bucket.nodup).1 (by simp [eq])
      have disj := PushFront.distinct p f h.bucket.chain.2.1.frame sep 1
      have pos := (PushFront.layout p f h.bound).position i hi
      unfold apart at disj ⊢
      rw [backPA]
      omega
  intro off ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  cases xs with
  | nil => rcases ok with rfl|rfl|rfl <;> exact h.table.pair h.small 8 _
  | cons y ys =>
    rcases ok with rfl|rfl|rfl <;>
      exact .inr (before p h.table h.small h.bucket.chain.2.1.frame _ 1)

theorem repairShape (base : PAddr) (b : BootConfig) (k : Nat) (xs : List PAddr) (m : Memory) :
    Shape m (repair base b k xs m) :=
  (Shape.put _ _ _ _).trans (Shape.put _ _ _ _)

theorem unlinkShape (l : Bounds b k a xs base cap) (m : Memory) : Shape m (unlink base b k a xs m) :=
  (repairShape _ _ _ _ _).trans (PushFront.linksEdit l.here _).toShape

theorem effect (l : Bounds b k a xs base cap) (m : Memory) : Effect b k a xs m (detach base b k a xs m) base := by
  refine ⟨(unlinkShape l m).trans ((Shape.put _ _ _ _).trans (Shape.put _ _ _ _)),?_⟩
  intro q len x old hd prev removed size tag
  have kept := (PushFront.linksEdit l.here (repair base b k xs m)).keep
    (other (other old hd (Lists.front xs)) prev 0) removed
  exact other (other kept size (BitVec.ofNat 64 xs.length)) tag 0

theorem lengthAt (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Word (unlink base b k a xs s.mem) (field base k 16) 8 (BitVec.ofNat 64 (a :: xs).length) :=
  (PushFront.linksEdit l.here (repair base b k xs _)).keep
    (other (other h.bucket.length (l.pair 0 16) (Lists.front xs)) (l.field 16 (by decide)) 0)
    (.inr (l.before 16 0))

end M0.Runtime.Kspace.Pool.Detach
