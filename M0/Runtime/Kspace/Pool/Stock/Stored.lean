import M0.Runtime.Kspace.Pool.Stock.Table

/-! The global buddy set after a removal, interleaved with reservations
of IDs by this pool or other pools. The count of issued IDs is no
longer determined by the number of occupied orders. -/
namespace M0.Runtime.Kspace.Pool.Stock
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Bucket Copy)
open Report (Word)
open PushFront (totalPA field)

/- The headers and their chains are valid even after a descriptor
has joined a different pool. Only the initial, single-pool case
requires every nonmember to have tag zero. -/
structure Buckets (b : BootConfig) (m : Memory) (model : Model) : Prop where
  live : Live model
  source : Word m ListId.counter 8 model.source
  amount : Word m totalPA 8 model.amount
  bucket : ∀ k, k < 32 → Bucket b m k (model.tag k) (model.heads k)

structure Stored (b : BootConfig) (m : Memory) (model : Model) : Prop
    extends Buckets b m model where
  outside : ∀ {a}, Slot.Frame b a → (∀ k, k < 32 → a ∉ model.heads k) →
    Word m (Slot.pa b a 7) 8 0

variable {b : BootConfig} {m n : Memory} {model : Model} {k : Nat} {a : PAddr}

theorem Stored.ofLists (stored : Lists.Stored b m model) : Stored b m model :=
  ⟨⟨Live.ofIssued stored.issued,stored.source,stored.amount,stored.bucket⟩,stored.outside⟩

namespace Buckets
variable (h : Buckets b m model)
theorem atTable (h : Buckets b m model) : Detach.Buckets b m model Buddy.set 32 :=
  ⟨h.live,h.source,h.amount,fun k small => Insertion.Bucket.global_iff.mpr (h.bucket k small)⟩

theorem ofTable (h : Detach.Buckets b m model Buddy.set 32) : Buckets b m model :=
  ⟨h.live,h.source,h.amount,fun k small => Insertion.Bucket.global_iff.mp (h.bucket k small)⟩

include h

theorem descriptor (small : k < 32) (hit : a ∈ model.heads k) :
    Word m (Slot.pa b a 7) 8 (model.tag k) :=
  h.atTable.descriptor small hit

theorem tag (small : k < 32) (hit : a ∈ model.heads k) : model.tag k ≠ 0 :=
  h.atTable.tag small hit

theorem disjoint {j : Nat} (left : j < 32) (right : k < 32)
    (first : a ∈ model.heads j) (second : a ∈ model.heads k) : j = k :=
  h.atTable.disjoint left right first second

theorem absent (tag0 : Word m (Slot.pa b a 7) 8 0) (k : Nat) (small : k < 32) :
    a ∉ model.heads k :=
  h.atTable.absent tag0 k small

theorem free (cell : Slot.Cell b m a) (k : Nat) (small : k < 32) : a ∉ model.heads k :=
  h.atTable.free cell k small

/-- Transport the lists when the call reserves IDs elsewhere or debits
the total. Only members' descriptors belong to this pool. -/
theorem transport {id total : PAddr}
    (le : model.source.toNat ≤ id.toNat) (counter : Word n ListId.counter 8 id)
    (sum : Word n totalPA 8 total)
    (header : ∀ {k}, k < 32 → ∀ {off x}, Word m (field k off) 8 x → off ∈ [0,8,16,24] →
      Word n (field k off) 8 x)
    (keep : ∀ {a k}, k < 32 → a ∈ model.heads k → Slot.Frame b a → Copy b m n a) :
    Buckets b n {model with source := id,amount := total} :=
  ofTable (h.atTable.transport le counter sum header keep)

theorem insert {id : PAddr}
    (room : model.tag k = 0 → model.source.toNat + 1 < 2^64)
    (label : id = if model.tag k = 0 then model.source else model.tag k)
    (counter : Word n ListId.counter 8 (Stock.insert model a k).source)
    (sum : Word n totalPA 8 model.amount)
    (here : Bucket b n k id (a :: model.heads k))
    (other : ∀ {j}, j < 32 → k ≠ j → Bucket b n j (model.tag j) (model.heads j)) :
    Buckets b n (Stock.insert model a k) :=
  ofTable (h.atTable.insertAt room label counter sum (Insertion.Bucket.global_iff.mpr here)
    (fun small diff => Insertion.Bucket.global_iff.mpr (other small diff)))

end Buckets
end M0.Runtime.Kspace.Pool.Stock
