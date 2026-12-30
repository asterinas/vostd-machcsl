import M0.Runtime.Kspace.Pool.Success.Inventory

/-! An interval's interior remains available whenever each of its
unused descriptors is preserved. It suffices to check the starting
address of that descriptor's frame in the original coverage. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)

variable {b : BootConfig} {m n : Memory} {g : Model}

theorem Inventory.move (h : Inventory b m g)
    (cells : ∀ {a}, Slot.Frame b a → Covered g a.toNat → Slot.Cell b m a → Slot.Cell b n a) :
    Inventory b n g := by
  intro j small z hit
  have old := h j small z hit
  refine ⟨old.toBlock,?_⟩
  intro a frame lo hi
  exact cells frame ⟨⟨z,j⟩,hit,Nat.le_of_lt lo,hi⟩ (old.free frame lo hi)

theorem Inventory.copy (h : Inventory b m g)
    (keep : ∀ {a}, Slot.Frame b a → Covered g a.toNat → Lists.Copy b m n a) :
    Inventory b n g :=
  h.move fun frame hit => Lists.Copy.cell (keep frame hit)

end M0.Runtime.Kspace.Pool.Success
