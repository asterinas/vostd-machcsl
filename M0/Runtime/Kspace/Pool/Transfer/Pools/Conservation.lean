import M0.Runtime.Kspace.Pool.Transfer.Pools.Account
import M0.Runtime.Kspace.Pool.Transfer.Pools.Stack

/-! Project exact byte accounting from the same execution witness
that justifies the memory postcondition. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

variable {b : BootConfig} {s t : State} {g : Model} {d : Nat} {y : View}

theorem Post.transfer (post : Post b g s t d y) (p : Plan b) (ok : Exact g 32) :
    let k := (s.regs.get 12).toNat
    Balanced g y ∧ y.l.amount.toNat ≤ Buddy.chunkBytes k ∧
      (Serve.granted g k → y.l.amount.toNat = Buddy.chunkBytes k) := by
  obtain ⟨k,order,small,steps⟩ := post.trace
  have eq : (ord k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [order,eq]
  exact accounting ok small (steps (heap p g s.mem)) post.complete

theorem Post.accounted (post : Post b g s t d y) (p : Plan b) (ok : Exact g 32) :
    Balanced g y := (post.transfer p ok).1

theorem Post.counters (post : Post b g s t d y) (p : Plan b) (ok : Exact g 32) :
    Word t.mem PushFront.totalPA 8 y.g.amount ∧
    Word t.mem (Insertion.totalPA Local.primary 18) 8 y.l.amount ∧
    y.g.amount.toNat + y.l.amount.toNat = g.amount.toNat :=
  ⟨post.stored.globalAmount,post.stored.localAmount,(post.accounted p ok).total⟩

end M0.Runtime.Kspace.Pool.Transfer.Pools
