import M0.Runtime.Kspace.Pool.Success.Prepare
import M0.Runtime.FrameAllocator.Lists.Coverage

/-! After popping a block, the only missing bytes are in the popped
interval. Re-enlisting a right half shrinks this interval by exactly
that half and preserves the uniqueness of all remaining blocks.
The argument ranges over arbitrary physical bytes. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Block)
open Buddy (chunkBytes)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

def Covered (m : Model) (pos : Nat) :=
  ∃ x : Block, x.addr ∈ m.heads x.order ∧ x.contains pos

def Exclusive (m : Model) :=
  ∀ ⦃x y : Block⦄ ⦃pos⦄, x.addr ∈ m.heads x.order → y.addr ∈ m.heads y.order →
    x.contains pos → y.contains pos → x = y

structure Coverage (initial current : Model) (a : PAddr) (k : Nat) : Prop where
  unique : Exclusive current
  inside : ∀ ⦃pos⦄, (Block.mk a k).contains pos → Covered initial pos
  remaining : ∀ pos, Covered current pos ↔ Covered initial pos ∧ ¬ (Block.mk a k).contains pos

namespace Coverage

variable {b : BootConfig} {m n : Model} {a : PAddr} {k req : Nat} {xs : List PAddr}

private theorem pop_mem (head : m.heads k = a :: xs) (nodup : (m.heads k).Nodup) (x : Block) :
    x.addr ∈ (Stock.pop m k).heads x.order ↔ x.addr ∈ m.heads x.order ∧ x ≠ ⟨a,k⟩ := by
  rcases x with ⟨u,i⟩
  by_cases eq : k = i
  · subst i
    rw [head] at nodup
    simp only [Stock.pop,ite_true,head,List.tail_cons,List.mem_cons,ne_eq,Block.mk.injEq,and_true]
    exact ⟨fun hit => ⟨.inr hit,fun eq => (List.nodup_cons.mp nodup).1 (eq ▸ hit)⟩,
      fun h => h.1.resolve_left h.2⟩
  simp only [Stock.pop,eq,ite_false,ne_eq,Block.mk.injEq,Ne.symm eq,and_false,not_false_eq_true,
    and_true]

theorem pop (unique : Exclusive m) (head : m.heads k = a :: xs) (nodup : (m.heads k).Nodup) :
    Coverage m (Stock.pop m k) a k := by
  have hit : a ∈ m.heads k := head.symm ▸ List.mem_cons_self
  have mem := pop_mem head nodup
  refine ⟨fun _ _ _ left right => unique ((mem _).mp left).1 ((mem _).mp right).1,
    fun _ inside => ⟨⟨a,k⟩,hit,inside⟩,?_⟩
  intro pos
  constructor
  · rintro ⟨x,member,contains⟩
    obtain ⟨old,ne⟩ := (mem x).mp member
    exact ⟨⟨x,old,contains⟩,fun inside => ne (unique old hit contains inside)⟩
  rintro ⟨⟨x,old,contains⟩,outside⟩
  exact ⟨x,(mem x).mpr ⟨old,fun eq => outside (eq ▸ contains)⟩,contains⟩

private theorem insert_mem (m : Model) (a : PAddr) (k : Nat) (x : Block) :
    x.addr ∈ (Stock.insert m a k).heads x.order ↔ x = ⟨a,k⟩ ∨ x.addr ∈ m.heads x.order := by
  rcases x with ⟨u,i⟩
  by_cases eq : k = i
  · subst i; simp [Stock.insert]
  simp [Stock.insert,eq,Ne.symm eq]

theorem step (h : Coverage m n a (k+1)) (block : Split.Block b a (k+1)) (small : k+1 < 32) :
    Coverage m (Stock.insert n (Split.right a k) k) a k := by
  let y : Block := ⟨Split.right a k,k⟩
  have halves (pos : Nat) : (Block.mk a (k+1)).contains pos ↔
      (Block.mk a k).contains pos ∨ y.contains pos := by
    simp only [y,Block.contains,Block.stop,block.right_nat small (Nat.lt_succ_self k),Split.double]
    omega
  have disjoint {pos : Nat} (right : y.contains pos) : ¬ (Block.mk a k).contains pos := by
    simp only [y,Block.contains,Block.stop,block.right_nat small (Nat.lt_succ_self k)] at right ⊢
    omega
  have fresh {pos : Nat} (right : y.contains pos) (old : Covered n pos) : False :=
    ((h.remaining pos).mp old).2 ((halves _).mpr (.inr right))
  have mem := insert_mem n (Split.right a k) k
  refine ⟨?_,fun _ left => h.inside ((halves _).mpr (.inl left)),?_⟩
  · intro x z pos first second l r
    rcases (mem x).mp first with rfl | old
    · rcases (mem z).mp second with rfl | prev
      · rfl
      exact (fresh l ⟨z,prev,r⟩).elim
    rcases (mem z).mp second with rfl | prev
    · exact (fresh r ⟨x,old,l⟩).elim
    exact h.unique old prev l r
  intro pos
  constructor
  · rintro ⟨x,member,contains⟩
    rcases (mem x).mp member with rfl | old
    · exact ⟨h.inside ((halves _).mpr (.inr contains)),disjoint contains⟩
    obtain ⟨prior,sep⟩ := (h.remaining pos).mp ⟨x,old,contains⟩
    exact ⟨prior,fun left => sep ((halves _).mpr (.inl left))⟩
  rintro ⟨prior,outside⟩
  by_cases right : y.contains pos
  · exact ⟨y,(mem y).mpr (.inl rfl),right⟩
  obtain ⟨x,old,contains⟩ := (h.remaining pos).mpr
    ⟨prior,fun big => right (((halves pos).mp big).resolve_left outside)⟩
  exact ⟨x,(mem x).mpr (.inr old),contains⟩

theorem distribute (h : Coverage m n a k) (block : Split.Block b a k) (small : k < 32)
    (le : req ≤ k) : Coverage m (Split.distribute a req k n) a req := by
  induction k generalizing n with
  | zero =>
    have : req = 0 := by omega
    subst req; exact h
  | succ k ih =>
    by_cases eq : req = k + 1
    · subst req; rw [Split.distribute_done]; exact h
    have lower : req ≤ k := by omega
    rw [Split.distribute,ite_eq_left lower]
    exact ih (h.step block small) (block.smaller (Nat.le_succ k)) (by omega) lower

theorem take (unique : Exclusive m) (head : m.heads k = a :: xs) (nodup : (m.heads k).Nodup)
    (block : Split.Block b a k) (small : k < 32) (le : req ≤ k) :
    Coverage m (result m req k a) a req := by
  have after := (pop unique head nodup).distribute block small le
  exact ⟨after.unique,after.inside,after.remaining⟩

end Coverage

/-- The only previous head which might have left a list is the head
just returned to the caller. The new right halves do not invalidate
the other direction of this implication. -/
theorem Unlisted.before {m : Model} {req k : Nat} {a y : PAddr} {xs : List PAddr}
    (out : Unlisted (result m req k a) y) (head : m.heads k = a :: xs) (diff : a ≠ y) :
    Unlisted m y := by
  intro j hj inside
  apply out j hj
  apply Split.retained
  by_cases same : k = j
  · subst j
    rw [head,List.mem_cons] at inside
    simpa only [Stock.pop,ite_true,head,List.tail_cons] using inside.resolve_left (Ne.symm diff)
  simpa only [Stock.pop,same,ite_false] using inside

theorem Ready.coverage {b : BootConfig} {m : Model} {a : PAddr} {req k : Nat}
    {s u : State} {r : RegMap} (h : Ready b m req k a s r u) (unique : Exclusive m) :
    Coverage m (result m req k a) a req := by
  obtain ⟨_,head,_⟩ := h.detached
  exact Coverage.take unique head (h.choice.stored.bucket k h.small).nodup h.interior.toBlock
    h.small h.lower

end M0.Runtime.Kspace.Pool.Success
