import M0.Runtime.FrameAllocator.Insertion.Links
import M0.Runtime.FrameAllocator.Insertion.Count
import M0.Runtime.FrameAllocator.Insertion.Activate

/-! A list splice writes the old head's back-link only if there
was an old head. Keeping that single write explicit allows other
buckets and the other pool to preserve their entire chains. -/
namespace M0.Runtime.FrameAllocator.Insertion.Splice
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def back (b : BootConfig) (base : PAddr) (k : Nat) : List PAddr → PAddr
  | [] => field base k 8
  | x :: _ => Slot.pa b x 1

def publish (b : BootConfig) (base lo : PAddr) (k : Nat) (id : PAddr)
    (xs : List PAddr) (m : Memory) : Memory :=
  put (back b base k xs) 8 (Unused.cursor lo)
    (put (field base k 0) 8 (Unused.cursor lo) (withTag b lo id m))

def linked (b : BootConfig) (base lo : PAddr) (k : Nat) (id : PAddr)
    (xs : List PAddr) (m : Memory) : Memory :=
  links b lo (publish b base lo k id xs m) (Lists.front xs)

def result (b : BootConfig) (base lo : PAddr) (cap k : Nat) (id total : PAddr)
    (xs : List PAddr) (m : Memory) : Memory :=
  Count.incTotal base cap k total (linked b base lo k id xs m) (BitVec.ofNat 64 xs.length)

structure Ready (b : BootConfig) (m : Memory) (base lo : PAddr) (cap k : Nat) (id total : PAddr)
    (xs : List PAddr) : Prop where
  table : Table base cap
  small : k < cap
  frame : Slot.Frame b lo
  aligned : lo.toNat % Buddy.chunkBytes k = 0
  absent : lo ∉ xs
  owned : Enlist.Owned b m lo k
  bucket : Bucket b m base k id xs
  amount : Word m (totalPA base cap) 8 total

structure Effect (b : BootConfig) (m n : Memory) (base lo : PAddr) (cap k : Nat)
    (xs : List PAddr) : Prop extends Shape m n where
  keep : ∀ {q len x}, Word m q len x → apart (header base k) 32 q len →
    apart (totalPA base cap) 8 q len → apart (Slot.pa b lo 0) 64 q len →
    (∀ a, xs.head? = some a → apart (Slot.pa b a 1) 8 q len) → Word n q len x

variable {b : BootConfig} {m n : Memory} {base lo id total : PAddr}
    {cap k : Nat} {xs : List PAddr}

theorem published (b : BootConfig) (base lo : PAddr) (k : Nat) (id : PAddr)
    (xs : List PAddr) (m : Memory) : Shape m (publish b base lo k id xs m) :=
  (Shape.put _ _ _ _).trans ((Shape.put _ _ _ _).trans (Shape.put _ _ _ _))

theorem shape (b : BootConfig) (base lo : PAddr) (k : Nat) (id : PAddr)
    (xs : List PAddr) (m : Memory) : Shape m (linked b base lo k id xs m) :=
  (published _ _ _ _ _ _ _).trans ((Shape.put _ _ _ _).trans (Shape.put _ _ _ _))

theorem slotApart {a : PAddr} (p : Plan b) (f : Slot.Frame b lo) (g : Slot.Frame b a)
    (diff : lo ≠ a) (i j : Nat) (hi : i < 8 := by decide) (hj : j < 8 := by decide) :
    apart (Slot.pa b lo i) 8 (Slot.pa b a j) 8 := by
  have sep := PushFront.distinct p f g diff j hj
  rw [apart,f.pa_eq p 0 (by decide)] at sep
  rw [apart,f.pa_eq p i hi]
  omega

namespace Ready
variable (h : Ready b m base lo cap k id total xs) (p : Plan b)
include h

theorem before {a : PAddr} (p : Plan b) (f : Slot.Frame b a) (j : Nat) (hj : j < 8 := by decide) :
    (totalPA base cap).toNat + 8 ≤ (Slot.pa b a j).toNat := by
  rw [h.table.last]
  exact Nat.le_trans h.table.below (f.afterDataAt p j hj)

theorem after {a : PAddr} (p : Plan b) (f : Slot.Frame b a) (off : PAddr) (j : Nat)
    (ok : off ∈ offsets := by decide) (hj : j < 8 := by decide) :
    (field base k off).toNat + 8 ≤ (Slot.pa b a j).toNat :=
  Nat.le_trans (h.table.bounds h.small off ok).2 (Nat.le_trans (Nat.le_add_right _ 8)
    (h.before p f j hj))

theorem writable : Has m (back b base k xs) 8 := by
  cases xs with
  | nil => exact ⟨_,h.bucket.tail⟩
  | cons a ys => exact ⟨_,h.bucket.chain.1.second⟩

theorem backOther (p : Plan b) (j : Nat) (hj : j < 8 := by decide) :
    apart (back b base k xs) 8 (Slot.pa b lo j) 8 := by
  cases xs with
  | nil => exact .inl (h.after p h.frame 8 j (by decide) hj)
  | cons a ys =>
    exact slotApart p h.bucket.chain.1.frame h.frame (fun eq => h.absent (List.mem_cons.mpr (.inl eq.symm)))
      1 j (by decide) hj

theorem backField (p : Plan b) (off : PAddr) (ok : off ∈ offsets := by decide)
    (ne : apart 8 8 off 8 := by decide) : apart (back b base k xs) 8 (field base k off) 8 := by
  cases xs with
  | nil => exact h.table.pair h.small 8 off (by decide) ok ne
  | cons a ys => exact .inr (h.after p h.bucket.chain.1.frame off 1 ok)

theorem backTotal (p : Plan b) : apart (back b base k xs) 8 (totalPA base cap) 8 := by
  cases xs with
  | nil => exact .inl (h.table.bounds h.small 8).2
  | cons a ys => exact .inr (h.before p h.bucket.chain.1.frame 1)

theorem length (p : Plan b) :
    Word (linked b base lo k id xs m) (field base k 16) 8 (BitVec.ofNat 64 xs.length) := by
  apply other _ (.inr (h.after p h.frame 16 1)) _
  apply other _ (.inr (h.after p h.frame 16 0)) _
  apply other _ (h.backField p 16) _
  apply other _ (h.table.pair h.small 0 16) _
  exact other h.bucket.length (.inr (h.after p h.frame 16 7)) _

theorem totalWord (p : Plan b) :
    Word (linked b base lo k id xs m) (totalPA base cap) 8 total := by
  apply other _ (.inr (h.before p h.frame 1)) _
  apply other _ (.inr (h.before p h.frame 0)) _
  apply other _ (h.backTotal p) _
  apply other _ (.inl (h.table.bounds h.small 0).2) _
  exact other h.amount (.inr (h.before p h.frame 7)) _

theorem effect (p : Plan b) :
    Effect b m (result b base lo cap k id total xs m) base lo cap k xs := by
  refine ⟨(shape _ _ _ _ _ _ _).trans ((Shape.put _ _ _ _).trans (Shape.put _ _ _ _)),?_⟩
  intro q len x w head count frame prev
  have fieldAt (j : PAddr) (ok : j ∈ offsets := by decide) : apart (field base k j) 8 q len := by
    have pos := h.table.slot h.small j ok
    unfold apart at head ⊢
    omega
  have cell (j : Nat) (ok : j < 8 := by decide) : apart (Slot.pa b lo j) 8 q len := by
    rw [apart,h.frame.pa_eq p 0 (by decide)] at frame
    rw [apart,h.frame.pa_eq p j ok]
    omega
  have last : apart (back b base k xs) 8 q len := by
    cases xs with
    | nil => exact fieldAt 8
    | cons a ys => exact prev a rfl
  apply other _ count _
  apply other _ (fieldAt 16) _
  apply other _ (cell 1) _
  apply other _ (cell 0) _
  apply other _ last _
  apply other _ (fieldAt 0) _
  exact other w (cell 7) _

end Ready
end M0.Runtime.FrameAllocator.Insertion.Splice
