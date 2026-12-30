import M0.Runtime.Kspace.Pool.Transfer.Pools.Spec
import M0.Runtime.Kspace.Pool.Transfer.Global.Model

/-! The number of fresh IDs spent by a split is bounded by its
depth. The bound also covers reusing an ID for an empty list. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

theorem insert_source (m : Model) (a : PAddr) (k : Nat) :
    (Stock.insert m a k).source.toNat ≤ m.source.toNat + 1 := by
  simp only [Stock.insert]
  split
  · rw [BitVec.toNat_add,show (1 : PAddr).toNat = 1 by rfl]
    exact Nat.mod_le _ _
  omega

theorem current_source (g : Model) (k : Nat)
    (budget : g.source.toNat + (selected g k-k) ≤ 2^63-1) :
    (Serve.current g k).source.toNat ≤ g.source.toNat + (selected g k-k) := by
  rw [Serve.current]
  split
  · exact (Global.Advanced.distribute (m := Stock.pop g (selected g k))
      (req := k) (k := selected g k) (Serve.block g k) budget).upper
  omega

end M0.Runtime.Kspace.Pool.Transfer.Pools
