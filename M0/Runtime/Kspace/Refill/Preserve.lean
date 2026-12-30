import M0.Runtime.Kspace.Refill.Delivery
import M0.Runtime.Kspace.Pool.Transfer.Global.Pair
import M0.Runtime.Kspace.Pool.Local.Boot

/-! The five publication writes cannot overlap free-list metadata.
This also preserves the descriptor of the page handed to the caller. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}

namespace Delivered
variable {old total : PAddr} {g l : Lists.Model} {a : PAddr} (h : Delivered b r q s t old total)
include h

theorem copy (p : Plan b) (frame : Slot.Frame b a) : Lists.Copy b s.mem t.mem a := by
  intro j x word small
  have above := frame.afterDataAt p j small
  exact h.keep word (.inl (Nat.le_trans (by decide +kernel) above))
    (.inl (Nat.le_trans (by decide +kernel) above)) (.inl (Nat.le_trans (by decide +kernel) above))
    ⟨.inl (Nat.le_trans (by decide +kernel) above),.inl (Nat.le_trans (by decide +kernel) above)⟩

theorem released (p : Plan b) (frame : Slot.Frame b a)
    (free : Insertion.Released b s.mem a) : Insertion.Released b t.mem a :=
  free.keep h.shape (h.copy p frame)

private theorem within {a len v} (word : Word s.mem a 8 v)
    {base : PAddr} (low : base.toNat ≤ a.toNat) (high : a.toNat + 8 ≤ base.toNat + len)
    (size : apart buddySizePA 8 base len := by decide +kernel)
    (lock : apart buddyLockPA 1 base len := by decide +kernel)
    (borrow : apart Pool.borrowPA 8 base len := by decide +kernel)
    (cache : Cache.Complete.Outside base len := by unfold Cache.Complete.Outside; decide +kernel) :
    Word t.mem a 8 v := by
  unfold Cache.Complete.Outside at cache
  unfold apart at size lock borrow cache
  refine h.keep word ?_ ?_ ?_ ?_ <;> simp only [Cache.Complete.Outside, apart] <;> omega

theorem stored (p : Plan b) (stock : Pool.Local.Stored b s.mem Pool.Local.primary g l) :
    Pool.Local.Stored b t.mem Pool.Local.primary g l := by
  have buckets := Pool.Transfer.Global.buckets stock
  refine stock.transport (buckets.transport (Nat.le_refl _) (h.keep buckets.source)
    (h.keep buckets.amount) ?_ (fun _ _ f => h.copy p f)) (h.keep stock.localAmount)
    ?_ (fun f => h.copy p f)
  · intro j small off x word ok
    have bounds := Lists.fieldBounds small ok
    exact h.within word bounds.1 bounds.2
  intro j small off x word ok
  have bounds := Pool.Local.table.bounds small off ok
  rw [Pool.Local.table.last] at bounds
  exact h.within word bounds.1 bounds.2

end Delivered

end M0.Runtime.Kspace.Refill
