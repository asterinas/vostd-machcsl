import M0.Runtime.Kspace.Pool.Detach.Preserve

/-! Specialize the generic separation and memory layout to the shared
32-order table. Both capacity and addresses follow from the ELF. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem globalTable : Insertion.Table Buddy.set 32 := by
  refine ⟨by decide,?_,by decide +kernel,?_,?_,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  · intro i h off ok
    exact Buddy.legalVA h off ok
  · intro i h
    exact (by decide +kernel : ∀ j : Fin 32, (Insertion.header Buddy.set j.val).toNat =
      (physical Buddy.set).toNat + 32 * j.val) ⟨i,h⟩
  intro i h off ok
  have all : ∀ k : Fin 32, ∀ j : Fin 4, let x := BitVec.ofNat 64 (8*j.val)
      (Insertion.field Buddy.set k.val x).toNat =
        (Insertion.header Buddy.set k.val).toNat + x.toNat := by decide +kernel
  simp only [Insertion.offsets,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl
  · exact all ⟨i,h⟩ 0
  · exact all ⟨i,h⟩ 1
  · exact all ⟨i,h⟩ 2
  exact all ⟨i,h⟩ 3

end M0.Runtime.Kspace.Pool.Detach
