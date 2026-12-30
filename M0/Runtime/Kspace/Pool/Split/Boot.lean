import M0.Runtime.Kspace.Pool.Split.Interior
import M0.Runtime.FrameAllocator.Drain.Result

namespace M0.Runtime.Kspace.Pool.Split.Interior
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Pools
open M0.Regions.Normalize
variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {m : Memory} {a : PAddr} {k : Nat}

theorem ofPublished {lock} (p : Plan b) (supply : Captured.Supply b c r)
    (cov : Descriptor.covered b) (h : Drain.Published b c m lock)
    (small : k < 32) (inside : a ∈ (Drain.finalModel b c).heads k) :
    Interior b m a k := by
  obtain ⟨j,mem,span⟩ := List.mem_flatMap.mp (Drain.member.mp inside)
  have bound := ((Drain.partition p supply cov mem).member span).2.1
  refine ⟨⟨h.stored.frame small inside,h.stored.aligned small inside,
    Nat.le_trans bound (Advance.bounded p supply mem).upper⟩,?_⟩
  intro u frame lt top
  have covers : (⟨a,k⟩ : Lists.Block).contains u.toNat := ⟨Nat.le_of_lt lt,top⟩
  refine (h.descriptors.unused frame).mpr ⟨(h.covers frame).mpr ⟨_,inside,covers⟩,?_⟩
  intro z hit
  have self : (⟨u,z⟩ : Lists.Block).contains u.toNat := ⟨Nat.le_refl _,Lists.Block.lt ⟨u,z⟩⟩
  have equal := h.unique (y := ⟨u,z⟩) inside (Drain.member.mpr hit) covers self
  have eq : a = u := congrArg Lists.Block.addr equal
  exact Nat.ne_of_lt lt (congrArg BitVec.toNat eq)

end M0.Runtime.Kspace.Pool.Split.Interior
