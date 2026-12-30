import M0.Runtime.Kspace.Cache.Refill.Spills

/-! Returning through the pool and cache only requires two read-only
caller frames and the live borrow words. The guard pointer and its
tag can change if the allocator needs the global lock. -/
namespace M0.Runtime.Kspace.Cache.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {initial r : RegMap} {m n : Memory} {d : Nat}

/-- Transfer the suspended caller across arbitrary nested calls. -/
theorem Suspended.transfer (saved : Suspended initial r d m) (room : Room d)
    (keep : ∀ {a k x}, Word m a k x → (poolFirst d).toNat ≤ a.toNat →
      a.toNat + k ≤ initStackPA.toNat + initStackSize → Word n a k x)
    (held : Word n Pool.borrowPA 8 (-1)) (cache : Word n Enter.borrowPA 8 (-1)) :
    Suspended initial r d n := by
  have l₂ := room.bound.2.1
  have l₃ := room.endAt
  have hi := room.upper
  refine ⟨?_,?_,held,cache⟩
  · intro i hi
    obtain ⟨lo,up⟩ := room.boundsFrame hi
    exact ⟨(saved.frame i hi).1,keep (saved.frame i hi).2 (by omega) (by omega)⟩
  intro i hi
  obtain ⟨lo,up⟩ := room.boundsPool hi
  exact ⟨(saved.saved i hi).1,keep (saved.saved i hi).2 (by omega) (by omega)⟩

end M0.Runtime.Kspace.Cache.Refill
