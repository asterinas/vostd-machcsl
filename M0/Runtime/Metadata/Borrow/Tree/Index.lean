import M0.Runtime.Metadata.Borrow.Tree.Spec
import M0.Runtime.Metadata.Borrow.Captured.Demand

/-! The unique route inside root slot 448. Absolute virtual addresses
are projected to the three remaining indices of its 512 GiB region.
The same L3 or L2 index under a different parent is a different route. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured

def parent (va : PAddr) := index3 va * 512 + index2 va
def position (va : PAddr) := parent va * 512 + index1 va

theorem parent_eq (va vb : PAddr) :
    parent va = parent vb ↔ index3 va = index3 vb ∧ index2 va = index2 vb := by
  have a : index2 va < 512 := slotBound va 18
  have b : index2 vb < 512 := slotBound vb 18
  unfold parent
  omega

theorem position_eq (va vb : PAddr) :
    position va = position vb ↔ parent va = parent vb ∧ index1 va = index1 vb := by
  have a : index1 va < 512 := slotBound va 9
  have b : index1 vb < 512 := slotBound vb 9
  unfold position
  omega

structure Route (b : BootConfig) (i : Nat) (va : PAddr) : Prop where
  top : index3 va = (Demand.start b + i) / 262144
  middle : parent va = (Demand.start b + i) / 512
  leaf : position va = Demand.start b + i

variable {b : BootConfig} {i j : PAddr}

theorem route (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    Route b i.toNat (target b i) := by
  have bound := pageBound p covered hi
  have top : index3 (target b i) = pageNo b i / 262144 % 512 := level3 p covered hi
  have middle : index2 (target b i) = pageNo b i / 512 % 512 := level2 p covered hi
  have leaf : index1 (target b i) = pageNo b i % 512 := level1 p covered hi
  have page : Demand.start b + i.toNat = pageNo b i := rfl
  constructor
  · omega
  · unfold parent
    omega
  unfold position parent
  omega

theorem route_injective (p : Plan b) (covered : Descriptor.covered b)
    (hi : i < Descriptor.pages b) (hj : j < Descriptor.pages b) :
    position (target b i) = position (target b j) ↔ i = j := by
  rw [(route p covered hi).leaf,(route p covered hj).leaf,Nat.add_left_cancel_iff]
  exact ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩

theorem loopBound (v : b.Valid) :
    i < Descriptor.pages b ↔ i.toNat < Demand.total b := by
  change i.toNat < (Descriptor.pages b).toNat ↔ _
  rw [(Descriptor.sizes v).2.2.1]
  rfl

end M0.Runtime.Metadata.Borrow.Tree
