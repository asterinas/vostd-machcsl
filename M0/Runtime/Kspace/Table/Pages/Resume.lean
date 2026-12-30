import M0.Runtime.Kspace.Table.Pages.Serve
import M0.Runtime.Kspace.Table.AllocEntry.Success.Resume
import M0.Runtime.Kspace.Table.Boot.Constants

/-! The hit path may touch the allocator's own spills, the cache
count and borrow word, and the free-byte counter. These effects are
disjoint from every word needed by the enclosing table operation. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open AllocEntry
variable {l : BitVec 8} {i : Nat} {cnt : BitVec 16} {root value : PAddr}

namespace Served

theorem enough (h : Served b s t d xs a old l) (lo : 48 ≤ d) : Cache.Request.Room d :=
  ⟨h.input.room.aligned,lo,Nat.le_trans (Nat.le_add_right d _) h.input.room.upper⟩

theorem preserved (h : Served b s t d xs a old l) (p : Plan b)
    (frame : Slot.Frame b root) (lo : 48 ≤ d) : Success.Preserved b root d s.mem t.mem := by
  have space := h.enough lo
  refine ⟨h.post.shape,?_⟩
  intro q width x word live
  apply h.post.keep word
  rcases live with stack | desc | ⟨rfl,rfl⟩
  · have gap : (Cache.Request.first d).toNat + 40 ≤ (spill d).toNat := by
      rw [space.endAt,h.input.room.base]
      omega
    refine ⟨.inl (Nat.le_trans gap stack.1),.inr (Nat.le_trans stack.2 (by decide +kernel)),
      .inr (Nat.le_trans stack.2 (by decide +kernel)),.inr (Nat.le_trans stack.2 (by decide +kernel))⟩
  · exact Pages.away space (Nat.le_trans (frame.afterDataAt p 0 (by decide)) desc.1)
  exact ⟨.inl (Nat.le_trans space.below (by decide +kernel)),by unfold Cache.Hit.Outside; decide +kernel⟩

theorem ro (h : Served b s t d xs a old l) (lo : 48 ≤ d) (prior : ReadOnly img s.mem) :
    ReadOnly img t.mem := by
  intro q k inside
  obtain ⟨low,high⟩ := Boot.constantRange inside
  exact h.post.keep (prior inside) ⟨.inl (Nat.le_trans (h.enough lo).below low),
    .inr (Nat.le_trans high (by decide +kernel)),.inr (Nat.le_trans high (by decide +kernel)),
    .inr (Nat.le_trans high (by decide +kernel))⟩

theorem resume (h : Served b s t d xs a old l) (p : Plan b)
    (ready : Ready b u root d i value l) (call : Called u s d l)
    (count : Word u.mem (Slot.pa b root 0) 2 cnt)
    (parent : Memset.Region b.ram root 4096) (child : Memset.Region b.ram a 4096)
    (diff : a ≠ root) (lo : 48 ≤ d) : Success.Input b u t root a d i l cnt :=
  Success.resume p ready call h.input count h.post.kept (h.preserved p ready.frame lo)
    parent child diff (by omega)

end Served
end M0.Runtime.Kspace.Table
