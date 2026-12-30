import M0.Runtime.Kspace.Pool.Transfer.Eval.Bounds

/-! A large transfer consumes its whole pending interval. The caller
sends only order-17 blocks, for which no buddy merge is attempted. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

def batch (a : PAddr) : Nat → Option Pending
  | 0 => none
  | n+1 => some ⟨a,17,n+1⟩

structure Sent (x y : View) (n : Nat) : Prop where
  clear : y.pending = none
  shared : y.g.source = y.l.source
  source : y.g.source.toNat ≤ x.g.source.toNat + n
  heads : y.g.heads = x.g.heads
  lower : ∀ i, i < 17 → y.l.heads i = x.l.heads i

theorem series (n : Nat)
    (share : x.g.source = x.l.source) (pending : x.pending = batch a n)
    (room : x.g.source.toNat + n ≤ 2^63-1) :
    ∃ y, (∀ heap : Heap, Caller.Series (model heap) x a n y) ∧ Sent x y n := by
  induction n generalizing x a with
  | zero => exact ⟨_,fun _ => .done,pending,share,Nat.le_refl _,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let z := credit x a 17
    have send : insert x a 17 z :=
      ⟨⟨n,pending⟩,fun ne => False.elim (ne rfl),fun _ => by rw [← share]; omega,rfl⟩
    have upcoming : z.pending = batch (a + Buddy.size 17) n := by
      cases n <;> simp [z,credit,pending,batch]
    have bound : z.g.source.toNat ≤ x.g.source.toNat + 1 := by
      rw [share]
      exact insert_source x.l a 17
    obtain ⟨y,steps,done⟩ := ih (x := z) (a := a+Buddy.size 17) rfl upcoming (by omega)
    refine ⟨y,fun h => .step send (steps h),done.clear,done.shared,?_,done.heads,?_⟩
    · have := done.source; omega
    intro i small
    rw [done.lower i small]
    simp [z,credit,Local.credit,Stock.insert,show 17 ≠ i by omega]

end M0.Runtime.Kspace.Pool.Transfer.Pools
