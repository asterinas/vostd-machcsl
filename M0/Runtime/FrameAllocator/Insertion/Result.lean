import M0.Runtime.FrameAllocator.Insertion.Splice

/-! Establish the ordinary list representation after either splice.
Only the predecessor field of an old head can change. All older
nodes retain both links and the same ID. -/
namespace M0.Runtime.FrameAllocator.Insertion.Splice
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m n : Memory} {base lo id total : PAddr}
    {cap k : Nat} {xs : List PAddr}

theorem Effect.descriptor {a : PAddr} (e : Effect b m n base lo cap k xs)
    (p : Plan b) (table : Table base cap) (small : k < cap) (fromFrame : Slot.Frame b lo)
    (toFrame : Slot.Frame b a) (diff : lo ≠ a) {j x} (w : Word m (Slot.pa b a j) 8 x)
    (ok : j < 8) (prev : ∀ y, xs.head? = some y → apart (Slot.pa b y 1) 8 (Slot.pa b a j) 8) :
    Word n (Slot.pa b a j) 8 x := by
  have low := toFrame.afterDataAt p j ok
  have high := table.below
  unfold bytes at high
  apply e.keep w _ _ (PushFront.distinct p fromFrame toFrame diff j ok) prev
  · rw [apart,table.headerAt k small]
    omega
  rw [apart,table.last]
  omega

namespace Ready
variable (h : Ready b m base lo cap k id total xs)
include h

theorem amountOut :
    Word (result b base lo cap k id total xs m) (totalPA base cap) 8 (total+Buddy.size k) :=
  same (((shape _ _ _ _ _ _ _).has ⟨_,h.amount⟩).put _ _ _) _

theorem afterCount (p : Plan b) {a : PAddr} (f : Slot.Frame b a) {j x} (ok : j < 8)
    (w : Word (linked b base lo k id xs m) (Slot.pa b a j) 8 x) :
    Word (result b base lo cap k id total xs m) (Slot.pa b a j) 8 x :=
  other (other w (.inl (h.after p f 16 j (by decide) ok)) _) (.inl (h.before p f j ok)) _

theorem node (p : Plan b) :
    Lists.Node b (result b base lo cap k id total xs m) k id lo 0 (Lists.front xs) := by
  have hold {j x} (ok : j < 8) (low : 2 ≤ j) (hi : j < 7) (w : Word m (Slot.pa b lo j) 8 x) :
      Word (result b base lo cap k id total xs m) (Slot.pa b lo j) 8 x := by
    apply h.afterCount p h.frame ok
    apply other _ (Activate.apartSlots p h.frame 1 j (by decide) ok (by omega)) _
    apply other _ (Activate.apartSlots p h.frame 0 j (by decide) ok (by omega)) _
    apply other _ (h.backOther p j ok) _
    apply other _ (.inl (h.after p h.frame 0 j (by decide) ok)) _
    exact other w (Activate.apartSlots p h.frame 7 j (by decide) ok (by omega)) _
  have keep := published b base lo k id xs m
  refine ⟨h.frame,h.aligned,h.afterCount p h.frame (by decide) ?_,h.afterCount p h.frame (by decide) ?_,
    hold (by decide) (by decide) (by decide) h.owned.order,
    hold (by decide) (by decide) (by decide) h.owned.ref,
    hold (by decide) (by decide) (by decide) h.owned.vtable,h.afterCount p h.frame (by decide) ?_⟩
  · exact other (same (keep.has ⟨_,h.owned.first⟩) _) (Activate.apartSlots p h.frame 1 0) _
  · exact same ((keep.has ⟨_,h.owned.second⟩).put _ _ _) _
  apply other _ (Activate.apartSlots p h.frame 1 7) _
  apply other _ (Activate.apartSlots p h.frame 0 7) _
  apply other _ (h.backOther p 7) _
  exact other (same ⟨_,h.owned.tag⟩ id) (.inl (h.after p h.frame 0 7)) _

theorem oldChain (p : Plan b) :
    Lists.Chain b (result b base lo cap k id total xs m) k id (Unused.cursor lo) xs := by
  cases xs with
  | nil => trivial
  | cons a ys =>
    have absent := h.absent
    have diff : lo ≠ a := fun eq => absent (List.mem_cons.mpr (.inl eq))
    have head := h.bucket.chain.1
    have rest := h.bucket.chain.2
    have e := h.effect p
    refine ⟨head.change ?_ ?_,rest.transport ?_⟩
    · apply h.afterCount p head.frame (by decide)
      apply other _ (slotApart p h.frame head.frame diff 1 1) _
      apply other _ (slotApart p h.frame head.frame diff 0 1) _
      exact same (((show Has m (Slot.pa b a 1) 8 from ⟨_,head.second⟩).put _ _ _).put _ _ _) _
    · intro j x w ok ne
      apply e.descriptor p h.table h.small h.frame head.frame diff w ok
      intro y eq
      cases eq
      exact Activate.apartSlots p head.frame 1 j (by decide) ok ne.symm
    intro y hit f j x w ok
    apply e.descriptor p h.table h.small h.frame f _ w ok
    · intro z eq
      cases eq
      exact slotApart p head.frame f (fun equal => (List.nodup_cons.mp h.bucket.nodup).1
        (equal.symm ▸ hit)) 1 j (by decide) ok
    intro eq
    exact absent (List.mem_cons_of_mem _ (eq.symm ▸ hit))

theorem bucketOut (p : Plan b) :
    Bucket b (result b base lo cap k id total xs m) base k id (lo::xs) := by
  have finish {off x} (ok : off ∈ offsets) (ne : apart 16 8 off 8)
      (w : Word (publish b base lo k id xs m) (field base k off) 8 x) :
      Word (result b base lo cap k id total xs m) (field base k off) 8 x := by
    apply other _ (.inr (h.table.bounds h.small off ok).2) _
    apply other _ (h.table.pair h.small 16 off (by decide) ok ne) _
    apply other _ (.inr (h.after p h.frame off 1 ok)) _
    exact other w (.inr (h.after p h.frame off 0 ok)) _
  refine ⟨finish (by decide) (by decide) ?_,finish (by decide) (by decide) ?_,?_,
    finish (by decide) (by decide) ?_,List.nodup_cons.mpr ⟨h.absent,h.bucket.nodup⟩,
    h.node p,h.oldChain p⟩
  · apply other _ (h.backField p 0) _
    exact same ((show Has m (field base k 0) 8 from ⟨_,h.bucket.head⟩).put _ _ _) _
  · cases xs with
    | nil =>
      exact same (((show Has m (field base k 8) 8 from ⟨_,h.bucket.tail⟩).put _ _ _).put _ _ _) _
    | cons a ys =>
      apply other _ (.inr (h.after p h.bucket.chain.1.frame 8 1)) _
      apply other _ (h.table.pair h.small 0 8) _
      exact other h.bucket.tail (.inr (h.after p h.frame 8 7)) _
  · rw [List.length_cons,BitVec.ofNat_add]
    exact other (same ⟨_,h.length p⟩ _) (.inr (h.table.bounds h.small 16).2) _
  apply other _ (h.backField p 24) _
  apply other _ (h.table.pair h.small 0 24) _
  exact other h.bucket.label (.inr (h.after p h.frame 24 7)) _

end Ready
end M0.Runtime.FrameAllocator.Insertion.Splice
