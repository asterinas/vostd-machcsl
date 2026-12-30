import M0.Runtime.Kspace.Table.Replenish.Recovered

/-! A sufficient check for another batch without a pool transfer.
This test is only used to iterate the constructor. The single-call
semantics also covers transfers and exhaustion. -/
namespace M0.Runtime.Kspace.Table.Replenish
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)

def Eligible (b : BootConfig) (d : Nat) (y : View) :=
  (balance y d b.harts).move = none ∧ available y ∧
  Bare.entryPC.toNat ≤ (selected y).toNat ∧ (selected y).toNat + 4096 ≤ linearLimit

instance (b : BootConfig) (d : Nat) (y : View) : Decidable (Eligible b d y) := by
  unfold Eligible
  infer_instance

def Admissible (b : BootConfig) (d : Nat) (y : View) :=
  y.g.source.toNat + 32 ≤ 2^63 - 1 ∧ Eligible b d y

instance (b : BootConfig) (d : Nat) (y : View) : Decidable (Admissible b d y) := by
  unfold Admissible
  infer_instance

end M0.Runtime.Kspace.Table.Replenish
