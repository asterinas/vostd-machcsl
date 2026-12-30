import M0.Runtime.Kspace.Pool.Release.Proof
import M0.Runtime.Kspace.Pool.Transfer.Global.Pair
import M0.Runtime.Kspace.Pool.Local.Boot

/-! Releasing the global pool only publishes its updated byte count
and clears its lock. Both free-list tables and the descriptors
of every managed page survive these two writes. -/
namespace M0.Runtime.Kspace.Pool.Release.Post
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {g l : Model} {s t : State} {a total : PAddr}
    (post : Post s t Buddy.base total)
include post

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,publish,unlock⟩ := post.writes
  exact publish.toShape.trans unlock.toShape

theorem copy (p : Plan b) (frame : Slot.Frame b a) : Lists.Copy b s.mem t.mem a := by
  obtain ⟨_,publish,unlock⟩ := post.writes
  exact Lists.Copy.trans (Lists.Copy.via p frame publish) (Lists.Copy.via p frame unlock)

private theorem within {q x} (word : Word s.mem q 8 x)
    {base : PAddr} {len : Nat} (low : base.toNat ≤ q.toNat)
    (high : q.toNat + 8 ≤ base.toNat + len)
    (size : apart buddySizePA 8 base len := by decide +kernel)
    (lock : apart buddyLockPA 1 base len := by decide +kernel) : Word t.mem q 8 x := by
  have area : apart buddySizePA 8 q 8 ∧ apart buddyLockPA 1 q 8 := by
    unfold apart at *
    omega
  exact post.keep word area.1 area.2

theorem stored (p : Plan b) (stock : Local.Stored b s.mem Local.primary g l) :
    Local.Stored b t.mem Local.primary g l := by
  have buckets := Transfer.Global.buckets stock
  refine stock.transport (buckets.transport (Nat.le_refl _) (post.keep buckets.source)
    (post.keep buckets.amount) ?_ (fun _ _ f => post.copy p f)) (post.keep stock.localAmount)
    ?_ (post.copy p)
  · intro j small off x word ok
    have bounds := Lists.fieldBounds small ok
    exact post.within word bounds.1 bounds.2
  intro j small off x word ok
  have bounds := Local.table.bounds small off ok
  rw [Local.table.last] at bounds
  exact post.within word bounds.1 bounds.2

end M0.Runtime.Kspace.Pool.Release.Post
