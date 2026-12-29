import M0.Runtime.FrameAllocator.Advance.Bounds
import M0.Runtime.FrameAllocator.Buddy.Range

/-! Match every argument passed through the allocator vtable to the
chunk splitter. Descriptor coverage bounds RAM, independently of
where an individual free physical interval lies in the linear map. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open Scan (Interval)
open Schedule (Job)

set_option maxHeartbeats 1050000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {x : Job}

private theorem rangeOf {lo hi : PAddr} (aligned : lo.toNat % 4096 = 0)
    (endPage : hi.toNat % 4096 = 0) (order : lo < hi) (small : hi.toNat < 2^45)
    (nz : lo ≠ 0) : Buddy.Range lo (hi-lo) := by
  have len := BitVec.toNat_sub_of_le (show lo ≤ hi from Nat.le_of_lt order)
  have ordered : lo.toNat < hi.toNat := order
  exact ⟨aligned,by omega,by omega,by omega,fun zero => False.elim (nz zero)⟩

theorem firstRange (p : Plan b) : Buddy.Range b.base (KA.linked.physBase-b.base) := by
  have start := (FrameMeta.endpoints p.valid).1
  apply rangeOf (by rw [start]; exact p.valid.basePage) (by decide +kernel)
    (Submit.ordered p) (by decide +kernel)
  intro zero
  rw [zero] at start
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq p.layout.low start.symm)

theorem range (p : Plan b) (supply : Captured.Supply b c r) (cov : Descriptor.covered b)
    (mem : x ∈ schedule b c) :
    Buddy.Range (value b c x).lo ((value b c x).hi-(value b c x).lo) := by
  have span := bounded p supply mem
  have limit := Nat.lt_of_le_of_lt (Nat.le_of_eq (FrameMeta.endpoints p.valid).2) (Buddy.limit p cov)
  exact rangeOf span.loAligned span.hiAligned span.nonempty (Nat.lt_of_le_of_lt span.upper limit)
    (begins p supply mem).2.2

end M0.Runtime.FrameAllocator.Advance
