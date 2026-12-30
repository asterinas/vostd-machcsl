import M0.Runtime.Kspace.Pool.Success.Coverage
import M0.Runtime.FrameAllocator.Lists.Partition

/-! An allocation changes the selected descriptor, the following
list node and any new halves. All of those are within the original
pool, so an arbitrary field of an unrelated descriptor is stable. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Block)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {b : BootConfig} {s t u : State} {a y z q base sp : PAddr} {cap req k len : Nat}
    {xs : List PAddr} {l : Model} {m : Memory}

/-- Preserve arbitrary subword fields in descriptors outside the
original pool, including a live parent table's two-byte count. -/
def PreservesOutside (b : BootConfig) (l : Model) (m n : Memory) :=
  ∀ {z q len x}, Slot.Frame b z → ¬ Success.Covered l z.toNat → Word m q len x →
    (Slot.pa b z 0).toNat ≤ q.toNat → q.toNat + len ≤ (Slot.pa b z 0).toNat + 64 →
    Word n q len x

theorem apartFrame (p : Plan b) (frame : Slot.Frame b z) (other : Slot.Frame b y)
    (diff : y ≠ z) (lo : (Slot.pa b z 0).toNat ≤ q.toNat)
    (hi : q.toNat + len ≤ (Slot.pa b z 0).toNat + 64) :
    apart (Slot.pa b y 0) 64 q len := by
  have left := PushFront.distinct p other frame diff 0
  have right := PushFront.distinct p frame other (Ne.symm diff) 0
  unfold apart at *
  omega

theorem notHead (member : a ∈ l.heads k) (out : ¬ Covered l z.toNat) : a ≠ z := by
  rintro rfl
  exact out ⟨⟨a,k⟩,member,Nat.le_refl _,Block.lt ⟨a,k⟩⟩

theorem beforeDescriptor (p : Plan b) (tbl : Insertion.Table base cap) (frame : Slot.Frame b z)
    (lo : (Slot.pa b z 0).toNat ≤ q.toNat) :
    (physical base).toNat + Insertion.bytes cap ≤ q.toNat :=
  Nat.le_trans tbl.below (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo)

theorem detachOutside (p : Plan b) (h : Detach.Ready b s req k a xs (l.tag k) base cap)
    (head : l.heads k = a :: xs)
    (post : Detach.Post b s u req k a xs (l.tag k) base) :
    PreservesOutside b l s.mem u.mem := by
  intro z q len x f out word lo hi
  have front := apartFrame p f post.frame (notHead (k := k) (head.symm ▸ List.mem_cons_self) out) lo hi
  have low := beforeDescriptor p h.table f lo
  have sep (off : PAddr) (ok : off ∈ Insertion.offsets := by decide) :
      apart (Insertion.field base k off) 8 q len := by
    have bound := (h.table.bounds h.small off ok).2
    rw [h.table.last] at bound
    unfold Insertion.bytes at low
    exact .inl (by omega)
  have last := (PushFront.layout p post.frame h.bound).position 7
  refine post.effect.keep word (sep 0) ?_ (by unfold apart at front ⊢; omega)
    (sep 16) (by unfold apart at front ⊢; omega)
  cases xs with
  | nil => exact sep 8
  | cons y ys =>
    have diff : y ≠ z := by
      rintro rfl
      exact out ⟨⟨y,k⟩,head.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self,
        Nat.le_refl _,Block.lt ⟨y,k⟩⟩
    have nextFrame := h.bucket.chain.2.1.frame
    have nextSep := apartFrame p f nextFrame diff lo hi
    have pos := (PushFront.layout p nextFrame h.bound).position 1
    rw [Detach.backPA]
    unfold apart at nextSep ⊢
    omega

theorem divideOutside (p : Plan b) (tbl : Insertion.Table base cap) (small : k < cap)
    (member : a ∈ l.heads k) (interior : Split.Interior b u.mem a k)
    (before : PreservesOutside b l m u.mem)
    (step : Divide.Post b u t a sp req k (Stock.pop l k) base cap) :
    PreservesOutside b l m t.mem := by
  have bound := Nat.lt_of_lt_of_le small tbl.capacityOK
  intro z q len x f out word lo hi
  have high := Nat.le_trans (f.afterDataAt p 0 (by decide)) lo
  have front := apartFrame p f interior.frame (notHead member out) lo hi
  have pos := (PushFront.layout p interior.frame bound).position 2
  refine step.effect.keep (before f out word lo hi)
    (.inl (Nat.le_trans step.layout.below (Nat.le_trans (by decide +kernel) high)))
    (by unfold apart at front ⊢; omega)
    (.inl (Nat.le_trans (by decide +kernel) high)) ?_ ?_
  · intro i _ lt
    have low := beforeDescriptor p tbl f lo
    rw [apart,tbl.headerAt i (Nat.lt_trans lt small)]
    unfold Insertion.bytes at low
    exact .inl (by omega)
  intro i _ lt
  refine apartFrame p f (interior.half bound lt).frame ?_ lo hi
  intro eq
  subst z
  have pos := interior.right_nat bound lt
  have ltSize := Split.grow lt
  refine out ⟨⟨a,k⟩,member,?_,?_⟩
  · change a.toNat ≤ _; omega
  change _ < a.toNat + Buddy.chunkBytes k
  omega

theorem finishOutside {total} (p : Plan b) (tbl : Insertion.Table base cap) (bound : k < 32)
    (member : a ∈ l.heads k) (frame : Slot.Frame b a) (drop : Finish.Drop.Layout sp)
    (before : PreservesOutside b l m u.mem) (post : Finish.Post b u t req a sp total base cap) :
    PreservesOutside b l m t.mem := by
  intro z q len x f out word lo hi
  have high := Nat.le_trans (f.afterDataAt p 0 (by decide)) lo
  have front := apartFrame p f frame (notHead member out) lo hi
  have pos := (PushFront.layout p frame bound).position 5
  have low := beforeDescriptor p tbl f lo
  refine post.keep (before f out word lo hi) ?_ (by unfold apart at front ⊢; omega)
    (.inl (Nat.le_trans drop.below (Nat.le_trans (by decide +kernel) high)))
  rw [apart,tbl.last]
  unfold Insertion.bytes at low
  exact .inl (by omega)

end M0.Runtime.Kspace.Pool.Success
