import M0.Runtime.Kspace.Pool.Local.Update

/-! Move both free-list invariants through edits outside the pools.
The global part also works for single-pool operations. A descriptor
copy covers all eight words, including the unlisted tag. -/
namespace M0.Runtime.Kspace.Pool.Local
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open FrameAllocator.Insertion (field totalPA offsets)
open Report (Word)

variable {b : BootConfig} {g l : Model} {m n : Memory} {base : PAddr}

theorem Stored.transport (old : Stored b m base g l) (global : Stock.Buckets b n g)
    (total : Word n (totalPA base 18) 8 l.amount)
    (header : ∀ {i}, i < 18 → ∀ {off x}, Word m (field base i off) 8 x →
      off ∈ offsets → Word n (field base i off) 8 x)
    (copy : ∀ {a}, Slot.Frame b a → Lists.Copy b m n a) : Stored b n base g l :=
  ⟨global.live,old.localLive,old.shared,global.source,old.distinct,global.amount,total,
    global.bucket,fun _ small => (old.localBucket _ small).transport (header small) (fun _ => copy),
    fun f out loc => copy f (old.outside f out loc) (by decide)⟩

end M0.Runtime.Kspace.Pool.Local
