import M0.Runtime.Metadata.Inventory.ToRegions
import M0.Runtime.Metadata.Mark.MetadataPage.Link

/-! The frame allocator takes the same early allocator that was
previously read by the metadata scan. Recover both cursor values and
the span structure needed by the mixed-width lock operations. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open Report (alloc Word)

variable {b : BootConfig} {c : Cursors} {m t : Memory} {s u v : State}
    {a : PAddr} {k : Nat} {done : List Mark.Kind}

abbrev Live (b : BootConfig) (c : Cursors) (m : Memory) :=
  Fields b m c.low.tail 0 c.high.tail metaFrame

theorem preserve (fields : Live b c m) (shape : Shape m t)
    (keep : ∀ {a k v}, Word m a k v → alloc.toNat ≤ a.toNat →
      a.toNat+k ≤ alloc.toNat+64 → Word t a k v) : Live b c t :=
  Captured.Pool.transport fields shape keep

theorem afterInventoryShape (completed : Inventory.Completed b c u v) : Shape u.mem v.mem := by
  obtain ⟨_,_,scan,post,last⟩ := completed.history
  rw [last.mem]
  exact scan.edit.toShape.trans post.shape

theorem afterInventory (snapshot : Snapshot.Post s u b c.low.tail c.high.tail)
    (completed : Inventory.Completed b c u v) : Live b c v.mem := by
  apply preserve snapshot.fields (afterInventoryShape completed)
  intro a k x old lo hi
  have before {start : PAddr} {size : Nat}
      (safe : start.toNat + size ≤ alloc.toNat := by decide +kernel) :
      apart start size a k := .inl (Nat.le_trans safe lo)
  exact completed.keep old ⟨before,before,before,Nat.le_trans hi (by decide +kernel),before⟩

theorem afterReturn (p : Plan b) (fields : Live b c s.mem)
    (post : Mark.MetadataPage.Complete b c done s u) : Live b c u.mem := by
  apply preserve fields post.shape
  intro a k x old lo hi
  have before {start : PAddr} {size : Nat}
      (safe : start.toNat + size ≤ alloc.toNat := by decide +kernel) :
      apart start size a k := .inl (Nat.le_trans safe lo)
  exact post.keep p old before before before (Nat.le_trans hi (by decide +kernel))

end M0.Runtime.FrameAllocator
