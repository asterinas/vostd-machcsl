import M0.Runtime.Kspace.Cache.Request.Layout
import M0.Runtime.Kspace.Pool.Transfer.Global.Pair
import M0.Runtime.Kspace.Pool.Success.Retained
import M0.Runtime.Kspace.Pool.Transfer.Pools.Spec

/-! The two buddy pools remain available across the construction
of page tables. List headers, IDs and released locks live between
the stack and the descriptor array, outside the cache hit writes.
Whole cells are preserved for every page inside a free block. Nonmembers need the list
tag at offset 56. -/
namespace M0.Runtime.Kspace.Table.Reserve
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t : State} {m n : Memory} {root child a z q : PAddr}
    {d k : Nat} {y : View}

def Fixed (q : PAddr) (k : Nat) :=
  initRoPA.toNat ≤ q.toNat ∧ q.toNat + k ≤ Input.Tail.apPA.toNat ∧
  Cache.Hit.Outside q k ∧ apart preemptPA 4 q k

instance (q : PAddr) (k : Nat) : Decidable (Fixed q k) := by
  unfold Fixed Cache.Hit.Outside
  infer_instance

theorem Fixed.inside {p : PAddr} {len : Nat} (h : Fixed p len)
    (lo : p.toNat ≤ q.toNat) (hi : q.toNat + k ≤ p.toNat + len) : Fixed q k := by
  unfold Fixed Cache.Hit.Outside apart at *
  omega

def PoolWord (q : PAddr) (k : Nat) :=
  Fixed q k ∧ apart Pool.borrowPA 8 q k ∧ apart buddyLockPA 4 q k ∧
  apart (physical KA.frameCache) 112 q k

instance (q : PAddr) (k : Nat) : Decidable (PoolWord q k) := by
  unfold PoolWord
  infer_instance

theorem PoolWord.inside {p : PAddr} {len : Nat} (h : PoolWord p len)
    (lo : p.toNat ≤ q.toNat) (hi : q.toNat + k ≤ p.toNat + len) : PoolWord q k :=
  ⟨h.1.inside lo hi,by have gap := h.2; unfold apart at gap ⊢; refine ⟨?_,?_,?_⟩ <;> omega⟩

def Covered (y : View) (a : PAddr) :=
  Pool.Success.Covered y.g a.toNat ∨ Pool.Success.Covered y.l a.toNat

def Away (y : View) (a : PAddr) := ¬ Covered y a

theorem member {g : Lists.Model} (hit : a ∈ g.heads k) : Pool.Success.Covered g a.toNat :=
  ⟨⟨a,k⟩,hit,Nat.le_refl _,Lists.Block.lt ⟨a,k⟩⟩

abbrev Stored (b : BootConfig) (m : Memory) (y : View) :=
  Pool.Local.Stored b m Pool.Local.primary y.g y.l

theorem tag (stock : Stored b m y) (f : Slot.Frame b a) (out : Away y a) :
    Word m (Slot.pa b a 7) 8 0 :=
  stock.outside f (fun _ _ hit => out (.inl (member hit)))
    (fun _ _ hit => out (.inr (member hit)))

structure Keep (b : BootConfig) (y : View) (m n : Memory) : Prop where
  fixed : ∀ {q k v}, Word m q k v → Fixed q k → Word n q k v
  member : ∀ {a}, Slot.Frame b a → Covered y a → Lists.Copy b m n a
  zero : ∀ {a}, Slot.Frame b a → Word m (Slot.pa b a 7) 8 0 → Word n (Slot.pa b a 7) 8 0

theorem Stored.transport (old : Stored b m y)
    (fixed : ∀ {q k v}, Word m q k v → PoolWord q k → Word n q k v)
    (copy : ∀ {a}, Slot.Frame b a → Covered y a → Lists.Copy b m n a)
    (zero : ∀ {a}, Slot.Frame b a → Word m (Slot.pa b a 7) 8 0 → Word n (Slot.pa b a 7) 8 0) :
    Stored b n y := by
  have globalFacts := Pool.Transfer.Global.buckets old
  have buckets : Pool.Stock.Buckets b n y.g := by
    refine globalFacts.transport (Nat.le_refl _) (fixed globalFacts.source (by decide +kernel))
      (fixed globalFacts.amount (by decide +kernel)) ?_ (fun _ hit f =>
        copy f (.inl (member hit)))
    intro i small off x word ok
    have bounds := Lists.fieldBounds small ok
    exact fixed word (PoolWord.inside (by decide +kernel) bounds.1 bounds.2)
  refine ⟨buckets.live,old.localLive,old.shared,buckets.source,old.distinct,buckets.amount,
    fixed old.localAmount (by decide +kernel),buckets.bucket,?_,
    fun f out loc => zero f (old.outside f out loc)⟩
  intro i small
  apply (old.localBucket i small).transport _ (fun hit f => copy f (.inr (member hit)))
  intro off x word ok
  have bounds := Pool.Local.table.bounds small off ok
  rw [Pool.Local.table.last] at bounds
  exact fixed word (PoolWord.inside (by decide +kernel) bounds.1 bounds.2)

theorem Keep.stored (keep : Keep b y m n) (old : Stored b m y) : Stored b n y :=
  Stored.transport old (fun w area => keep.fixed w area.1) keep.member keep.zero

def BorrowWrites (m n : Memory) :=
  ∀ {q k v}, Word m q k v → initRoPA.toNat ≤ q.toNat →
    apart Cache.Enter.borrowPA 8 q k → apart Pool.borrowPA 8 q k → Word n q k v

theorem BorrowWrites.copy (keep : BorrowWrites m n) (p : Plan b) (frame : Slot.Frame b z) :
    Lists.Copy b m n z := by
  intro j v word small
  have high := frame.afterDataAt p j small
  exact keep word (Nat.le_trans (by decide +kernel) high)
    (.inl (Nat.le_trans (by decide +kernel) high)) (.inl (Nat.le_trans (by decide +kernel) high))

theorem Stored.borrow (old : Stored b m y) (p : Plan b) (keep : BorrowWrites m n) :
    Stored b n y := by
  exact Stored.transport old (fun w area => keep w area.1.1 area.1.2.2.1.1 area.2.1)
    (fun f _ => keep.copy p f) (fun f word => keep.copy p f word (by decide))

end M0.Runtime.Kspace.Table.Reserve
