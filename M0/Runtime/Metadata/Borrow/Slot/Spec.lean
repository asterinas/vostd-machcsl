import M0.Runtime.Metadata.Borrow.Captured.Pages

/-! A tracked frame and the doublewords in its descriptor. The
sentinel is read at byte offset 40. The vtable at offset 48 only
has to be writable because initialization did not assign it a value. -/
namespace M0.Runtime.Metadata.Borrow.Slot
open MachCSL M0.Early FrameMeta Allocation

def va (a : PAddr) (j : Nat) : PAddr :=
  ((a >>> 6) + Setup.metaBase) + BitVec.ofNat 64 (8 * j)

def index (b : BootConfig) (a : PAddr) : Nat :=
  (a.toNat - (trackedStart b).toNat) / 4096

def pa (b : BootConfig) (a : PAddr) (j : Nat) : PAddr :=
  Descriptor.cell (selectedCursor b).tail (index b a) j

structure Frame (b : BootConfig) (a : PAddr) : Prop where
  lower : trackedStart b ≤ a
  upper : a < b.limit
  aligned : a.toNat % 4096 = 0

/-- Payload and allocator metadata are initialized to zero. A segment
constructor only changes the reference count and vtable at words 5 and 6. -/
def Side (b : BootConfig) (m : Memory) (a : PAddr) : Prop :=
  ∀ j, j < 8 → j ≠ 5 → j ≠ 6 → Report.Word m (pa b a j) 8 0

structure Cell (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  unused : Report.Word m (pa b a 5) 8 (-1)
  vtable : Has m (pa b a 6) 8
  side : Side b m a

def Fresh (b : BootConfig) (m : Memory) : Prop :=
  ∀ a, Frame b a → Cell b m a

end M0.Runtime.Metadata.Borrow.Slot
