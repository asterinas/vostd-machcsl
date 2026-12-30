import M0.Runtime.Kspace.Pool.Transfer.Pools.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Coverage

/-! Track every free byte across a refill. While a block is in transit,
it belongs to neither pool. The uninserted suffix is contiguous, even
when a single allocation becomes many local maximum-order blocks. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Block)
open Buddy (chunkBytes)
open Success (Covered Exclusive)

variable {g m : Model} {x : View} {a : PAddr} {k n pos : Nat}

def Pending.stop (p : Pending) := p.addr.toNat + p.count * chunkBytes p.order

def InFlight (x : View) (pos : Nat) : Prop :=
  match x.pending with
  | none => False
  | some p => p.addr.toNat ≤ pos ∧ pos < p.stop

structure Partition (g : Model) (x : View) : Prop where
  localUnique : Exclusive x.l
  cover : ∀ pos, Covered g pos ↔ Covered x.g pos ∨ Covered x.l pos ∨ InFlight x pos
  disjoint : ∀ pos, Covered x.g pos → ¬Covered x.l pos
  removed : ∀ pos, InFlight x pos → ¬Covered x.g pos ∧ ¬Covered x.l pos

theorem pieces (k : Nat) :
    2^(k-17) * chunkBytes (min k 17) = chunkBytes k := by
  by_cases small : k ≤ 17
  · rw [Nat.min_eq_left small,Nat.sub_eq_zero_of_le small,Nat.pow_zero,Nat.one_mul]
  rw [Nat.min_eq_right (by omega),← Caller.Series.splitSize (by omega)]

theorem InFlight.clear (empty : x.pending = none) : ¬InFlight x pos := by
  simp only [InFlight,empty,not_false_eq_true]

theorem InFlight.allocate (hit : Serve.granted x.g k) :
    InFlight (after x k) pos ↔ (Block.mk (Serve.block x.g k) k).contains pos := by
  simp only [InFlight,after,hit,ite_true,Pending.stop,pieces,Block.contains,Block.stop]

theorem Pending.advance (fits : (Pending.mk a 17 (n+2)).stop < 2^64) :
    (a + Buddy.size 17).toNat = a.toNat + chunkBytes 17 ∧
      (Pending.mk (a + Buddy.size 17) 17 (n+1)).stop = (Pending.mk a 17 (n+2)).stop := by
  simp only [Pending.stop,Nat.succ_mul] at fits
  have addr : (a + Buddy.size 17).toNat = a.toNat + chunkBytes 17 := by
    rw [BitVec.toNat_add,Buddy.size_nat (by decide),Nat.mod_eq_of_lt (by omega)]
  exact ⟨addr,by simp only [Pending.stop,addr,Nat.succ_mul]; omega⟩

theorem InFlight.credit (head : x.pending = some ⟨a,k,n+1⟩)
    (long : 1 < n+1 → k = 17) (fits : (Pending.mk a k (n+1)).stop < 2^64) :
    (InFlight x pos ↔ (Block.mk a k).contains pos ∨ InFlight (Pools.credit x a k) pos) ∧
    (InFlight (Pools.credit x a k) pos → ¬ (Block.mk a k).contains pos) := by
  cases n with
  | zero =>
    simp [InFlight,Pools.credit,head,Block.contains,Block.stop,Pending.stop]
  | succ n =>
    have eq := long (by omega)
    subst k
    obtain ⟨addr,stop⟩ := Pending.advance fits
    simp only [InFlight,Pools.credit,head,stop,addr,Block.contains,Block.stop]
    simp only [Pending.stop,Nat.succ_mul]
    omega

namespace Partition

theorem initial (g : Model) : Partition g (Pools.initial g) := by
  have free (i : Nat) : ¬Covered (Pools.initial g).l i := by
    rintro ⟨b,h,_⟩
    cases h
  refine ⟨(fun _ _ _ h => by cases h),?_,fun p _ => free p,?_⟩
  · intro pos
    simp only [free,InFlight.clear (x := Pools.initial g) rfl,or_false]
    rfl
  exact fun _ h => False.elim (InFlight.clear rfl h)

theorem reserved (h : Partition g x) (head : x.pending = some ⟨a,k,n+1⟩) :
    Covered g a.toNat ∧ ¬Covered x.g a.toNat := by
  have inside : InFlight x a.toNat := by
    simp only [InFlight,head,Pending.stop]
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Split.pos _))⟩
  exact ⟨(h.cover _).mpr (.inr (.inr inside)),(h.removed _ inside).1⟩

theorem allocate (h : Partition g x) (empty : x.pending = none)
    (hit : Serve.granted x.g k → Success.Coverage x.g (Serve.current x.g k) (Serve.block x.g k) k) :
    Partition g (after x k) := by
  by_cases found : Serve.granted x.g k
  · have cov := hit found
    refine ⟨h.localUnique,?_,?_,?_⟩
    · intro pos
      have before := h.cover pos
      simp only [InFlight.clear empty,or_false] at before
      rw [before,InFlight.allocate found]
      change _ ↔ Covered (Serve.current x.g k) pos ∨ Covered x.l pos ∨ _
      rw [cov.remaining]
      constructor
      · rintro (old | old)
        · by_cases inside : (Block.mk (Serve.block x.g k) k).contains pos
          · exact .inr (.inr inside)
          exact .inl ⟨old,inside⟩
        exact .inr (.inl old)
      rintro (⟨old,_⟩ | old | inside)
      · exact .inl old
      · exact .inr old
      exact .inl (cov.inside inside)
    · intro pos glob
      exact h.disjoint pos ((cov.remaining pos).mp glob).1
    intro pos flight
    have taken := (InFlight.allocate found).mp flight
    exact ⟨fun glob => ((cov.remaining _).mp glob).2 taken,h.disjoint pos (cov.inside taken)⟩
  have eq : (after x k).g = x.g := by simp [after,Serve.current,found]
  have clear : (after x k).pending = none := by simp [after,found]
  refine ⟨h.localUnique,?_,?_,fun _ flight => False.elim (InFlight.clear clear flight)⟩
  · intro pos
    rw [eq,h.cover]
    simp only [InFlight.clear clear,InFlight.clear empty,or_false]
    rfl
  rw [eq]
  exact h.disjoint

end Partition

end M0.Runtime.Kspace.Pool.Transfer.Pools
