import M0.Runtime.Kspace.Cache.Refill.Link

/-! Frame rule for a cache miss up to the count scan. The first
argument to keepAt may be a saved word of the enclosing function.
Only the two borrow flags can change above the caller's stack pointer. -/
namespace M0.Runtime.Kspace.Cache.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t : State} {d k : Nat} {q : PAddr} {z : BitVec (8*k)}

theorem Room.belowCaller (r : Room d) :
    (localFirst d).toNat + 104 ≤ (stamp d).toNat ∧
    (stamp d).toNat + 1 ≤ (poolFirst d).toNat ∧
    (poolFirst d).toNat + 64 ≤ (Request.first d).toNat := by
  exact ⟨by rw [r.alloc.2,r.tag.2.2]; omega,r.bound.1,r.bound.2.1⟩

namespace Post
variable (post : Post s t d) (h : Ready s d)
include post h

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,_,_,_,_,jump,claim,save,borrow,order,_,frame⟩ := post.steps
  have before := ((writes h jump).toShape.trans claim.writes.toShape).trans
    (save.writes.toShape.trans borrow.shape)
  exact before.trans (by rw [← order.mem]; exact frame.writes.toShape)

theorem keepAt (word : Word s.mem q k z)
    (lo : initStackPA.toNat + d ≤ q.toNat)
    (cache : apart Enter.borrowPA 8 q k) (pool : apart Pool.borrowPA 8 q k) :
    Word t.mem q k z := by
  obtain ⟨_,_,_,_,_,jump,claim,save,borrow,order,_,frame⟩ := post.steps
  obtain ⟨l₁,l₂,l₃⟩ := h.room.belowCaller
  have last : (Request.first d).toNat + 40 ≤ q.toNat := h.room.endAt ▸ lo
  have prior := (writes h jump).keep word (.inl last)
  have push := save.writes.keep (claim.writes.keep prior cache) (.inl (by omega))
  have tag : (stamp d).toNat + 1 ≤ q.toNat := by omega
  have taken := borrow.keep push pool (.inl tag)
  apply frame.writes.keep
  · rw [order.mem]
    exact taken
  exact .inl (show (localFirst d).toNat + 104 ≤ q.toNat by omega)

theorem keep (word : Word s.mem q k z) (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (cache : apart Enter.borrowPA 8 q k) (pool : apart Pool.borrowPA 8 q k) :
    Word t.mem q k z := by
  exact post.keepAt h word (Nat.le_trans (Nat.add_le_add_left h.room.upper _) lo) cache pool

theorem held : Word t.mem Enter.borrowPA 8 (-1) ∧ Word t.mem Pool.borrowPA 8 (-1) := by
  obtain ⟨_,_,_,_,_,_,claim,save,borrow,order,_,frame⟩ := post.steps
  obtain ⟨l₁,l₂,l₃⟩ := h.room.belowCaller
  have last := h.room.below
  have low : initRoPA.toNat ≤ Enter.borrowPA.toNat := by decide +kernel
  have high : initRoPA.toNat ≤ Pool.borrowPA.toNat := by decide +kernel
  have old := save.writes.keep claim.held
    (.inl (show (poolFirst d).toNat + 64 ≤ Enter.borrowPA.toNat by omega))
  have keep := borrow.keep old (by decide +kernel)
    (.inl (show (stamp d).toNat + 1 ≤ Enter.borrowPA.toNat by omega))
  constructor
  · apply frame.writes.keep _ (.inl (show (localFirst d).toNat + 104 ≤ Enter.borrowPA.toNat by omega))
    rw [order.mem]
    exact keep
  apply frame.writes.keep _ (.inl (show (localFirst d).toNat + 104 ≤ Pool.borrowPA.toNat by omega))
  rw [order.mem]
  exact borrow.held

end Post
end M0.Runtime.Kspace.Cache.Refill
