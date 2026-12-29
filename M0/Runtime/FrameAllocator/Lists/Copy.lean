import M0.Runtime.Metadata.Fill.Spec
import M0.Runtime.FrameAllocator.Lists.Transport

/-! Transport live and unused descriptors alike through a sequence
of disjoint updates. A frame absent from the intrusive lists has a
zero tag, whether reserved or free. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

namespace Copy

variable {b : BootConfig} {m n t : Memory} {a value : PAddr}

theorem trans (f : Copy b m n a) (g : Copy b n t a) : Copy b m t a :=
  fun w ok => g (f w ok) ok

theorem cell (f : Copy b m n a) (old : Slot.Cell b m a) : Slot.Cell b n a := by
  obtain ⟨v,table⟩ := old.vtable
  exact ⟨f old.unused (by decide),⟨v,f table (by decide)⟩,fun j ok l r => f (old.side j ok l r) ok⟩

theorem owned (f : Copy b m n a) (old : Fill.OwnedAt b m a value) : Fill.OwnedAt b n a value :=
  ⟨f old.table (by decide),f old.count (by decide),fun j ok l r => f (old.side j ok l r) ok⟩

theorem via {v size} (p : Plan b) (frame : Slot.Frame b a) (edit : Writes m n v size)
    (low : v.toNat+size ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Copy b m n a :=
  fun {_ _} w ok => edit.keep w (.inl (Nat.le_trans low (frame.afterDataAt p _ ok)))

end Copy
end M0.Runtime.FrameAllocator.Lists
