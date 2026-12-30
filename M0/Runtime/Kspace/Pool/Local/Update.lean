import M0.Runtime.Kspace.Pool.Local.Spec

/-! A cache refill credits the local byte total without changing the
global total again. Reusing a retained ID after a removal leaves the
shared source unchanged. A new ID advances both views of the source. -/
namespace M0.Runtime.Kspace.Pool.Local
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open FrameAllocator.Insertion (Bucket totalPA field)
open Report (Word)

set_option maxHeartbeats 1500000

def credit (l : Model) (a : PAddr) (k : Nat) : Model :=
  {Stock.insert l a k with amount := l.amount + Buddy.size k}

def advance (g l : Model) (k : Nat) : Model :=
  {g with source := if l.tag k = 0 then l.source + 1 else l.source}

def label (l : Model) (k : Nat) := if l.tag k = 0 then l.source else l.tag k

namespace Stored
variable {b : BootConfig} {m n : Memory} {base a u : PAddr} {g l : Model} {j k : Nat}
    (h : Stored b m base g l)
include h

theorem disjoint (left : j < 18) (right : k < 18)
    (first : a ∈ l.heads j) (second : a ∈ l.heads k) : j = k :=
  h.toBuckets.disjoint left right first second

theorem absent (zero : Word m (Slot.pa b a 7) 8 0) (small : k < 18) : a ∉ l.heads k :=
  h.toBuckets.absent zero k small

theorem globalAbsent (zero : Word m (Slot.pa b a 7) 8 0) (small : k < 32) : a ∉ g.heads k :=
  h.toGlobal.absent zero k small

theorem nz (k : Nat) : label l k ≠ 0 := by
  unfold label
  split
  · exact h.localLive.nonzero
  assumption

theorem different (frame : Slot.Frame b a) (small : k < 18) (away : a ∉ l.heads k) :
    ∃ v, Word m (Slot.pa b a 7) 8 v ∧ v ≠ label l k := by
  by_cases zero : l.tag k = 0
  · obtain ⟨id,word,less⟩ := h.fresh frame
    rw [h.shared] at less
    refine ⟨_,word,?_⟩
    simp only [label,zero,ite_true]
    exact fun eq => Nat.ne_of_lt less (congrArg BitVec.toNat eq)
  by_cases glob : ∀ i, i < 32 → a ∉ g.heads i
  · by_cases loc : ∀ i, i < 18 → a ∉ l.heads i
    · exact ⟨_,h.outside frame glob loc,(h.nz k).symm⟩
    simp only [Classical.not_forall,Classical.not_not] at loc
    obtain ⟨i,ok,hit⟩ := loc
    refine ⟨_,h.descriptor ok hit,?_⟩
    rw [label,ite_eq_right zero]
    intro eq
    exact away ((h.localLive.unique i k ok small eq zero) ▸ hit)
  simp only [Classical.not_forall,Classical.not_not] at glob
  obtain ⟨i,ok,hit⟩ := glob
  refine ⟨_,h.globalDescriptor ok hit,?_⟩
  rw [label,ite_eq_right zero]
  apply h.distinct i k ok small
  intro empty
  rw [h.globalLive.vacant i ok empty] at hit
  cases hit

theorem update (small : k < 18)
    (room : l.tag k = 0 → l.source.toNat + 1 < 2^64)
    (counter : Word n ListId.counter 8 (advance g l k).source)
    (globalTotal : Word n PushFront.totalPA 8 g.amount)
    (localTotal : Word n (totalPA base 18) 8 (l.amount + Buddy.size k))
    (here : Bucket b n base k (label l k) (a :: l.heads k))
    (other : ∀ {i}, i < 18 → k ≠ i → Bucket b n base i (l.tag i) (l.heads i))
    (global : ∀ i, i < 32 → Lists.Bucket b n i (g.tag i) (g.heads i))
    (outside : ∀ {x}, Slot.Frame b x → a ≠ x → x ∉ l.heads k → Word m (Slot.pa b x 7) 8 0 →
      Word n (Slot.pa b x 7) 8 0) :
    Stored b n base (advance g l k) (credit l a k) := by
  have le : g.source.toNat ≤ (advance g l k).source.toNat := by
    rw [h.shared,advance]
    simp only
    split
    · rename_i free
      rw [BitVec.toNat_add,show (1:PAddr).toNat = 1 by rfl,Nat.mod_eq_of_lt (room free)]
      omega
    exact Nat.le_refl _
  have local' := h.toBuckets.insertAt (k := k) (a := a) room rfl counter localTotal here other
  refine ⟨h.globalLive.advance le,local'.live,rfl,
    counter,?_,globalTotal,localTotal,global,local'.bucket,?_⟩
  · intro i j hi hj nz
    simp only [advance,credit,Stock.insert]
    split
    · have less := h.globalLive.below i hi
      rw [h.shared] at less
      exact fun eq => Nat.ne_of_lt less (congrArg BitVec.toNat eq)
    exact h.distinct i j hi hj nz
  intro x f glob loc
  have nei := loc k small
  simp only [credit,Stock.insert,ite_true,List.mem_cons,not_or] at nei
  refine outside f (Ne.symm nei.1) nei.2 (h.outside f glob ?_)
  intro i hi
  by_cases eq : k = i
  · subst i; exact nei.2
  simpa only [credit,Stock.insert,eq,ite_false] using loc i hi

end Stored
end M0.Runtime.Kspace.Pool.Local
