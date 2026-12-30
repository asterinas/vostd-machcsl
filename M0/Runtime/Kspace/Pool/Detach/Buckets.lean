import M0.Runtime.Kspace.Pool.Local.Update

/-! Recover the generic view of a single table from a pooled state. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Copy)
open FrameAllocator.Insertion (field totalPA offsets Bucket)
open Report (Word)

variable {b : BootConfig} {m n : Memory} {model g : Model} {base a : PAddr} {cap k : Nat}

namespace Buckets

theorem ofGlobal (h : Stock.Buckets b m model) : Buckets b m model Buddy.set 32 :=
  h.atTable

theorem toGlobal (h : Buckets b m model Buddy.set 32) : Stock.Buckets b m model :=
  Stock.Buckets.ofTable h

theorem ofLocal (h : Local.Stored b m base g model) : Buckets b m model base 18 :=
  h.toBuckets

variable (h : Buckets b m model base cap)
include h

theorem insert {id : PAddr}
    (room : model.tag k = 0 → model.source.toNat + 1 < 2^64)
    (label : id = if model.tag k = 0 then model.source else model.tag k)
    (counter : Word n ListId.counter 8 (Stock.insert model a k).source)
    (sum : Word n (totalPA base cap) 8 model.amount)
    (here : Bucket b n base k id (a :: model.heads k))
    (other : ∀ {j}, j < cap → k ≠ j → Bucket b n base j (model.tag j) (model.heads j)) :
    Buckets b n (Stock.insert model a k) base cap :=
  h.insertAt room label counter sum here other

end Buckets
end M0.Runtime.Kspace.Pool.Detach
