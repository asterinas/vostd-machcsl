import M0.Runtime.Kspace.Pool.Stock.Model
import M0.Runtime.FrameAllocator.Insertion.PoolSet

/-! A bucket table as seen by the splitting routine. The local and
global instantiations differ in address and capacity. Neither needs
to own the other pool's unlisted descriptors. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Copy)
open FrameAllocator.Insertion (field totalPA offsets Bucket)
open Report (Word)

structure Buckets (b : BootConfig) (m : Memory) (model : Model) (base : PAddr) (cap : Nat) : Prop where
  live : Stock.Live model cap
  source : Word m ListId.counter 8 model.source
  amount : Word m (totalPA base cap) 8 model.amount
  bucket : ∀ k, k < cap → Bucket b m base k (model.tag k) (model.heads k)

variable {b : BootConfig} {m n : Memory} {model : Model} {base a : PAddr} {cap k : Nat}

namespace Buckets

variable (h : Buckets b m model base cap)
include h

theorem descriptor (small : k < cap) (hit : a ∈ model.heads k) :
    Word m (Slot.pa b a 7) 8 (model.tag k) := by
  obtain ⟨_,_,node⟩ := (h.bucket k small).chain.get hit
  exact node.tag

theorem tag (small : k < cap) (hit : a ∈ model.heads k) : model.tag k ≠ 0 := by
  intro eq
  rw [h.live.vacant k small eq] at hit
  cases hit

theorem disjoint {j : Nat} (left : j < cap) (right : k < cap)
    (first : a ∈ model.heads j) (second : a ∈ model.heads k) : j = k := by
  have eq := (h.descriptor left first).symm.trans (h.descriptor right second)
  exact h.live.unique j k left right (congrArg Prod.fst (Option.some.inj eq)) (h.tag right second)

theorem absent (zero : Word m (Slot.pa b a 7) 8 0) (k : Nat) (small : k < cap) :
    a ∉ model.heads k := by
  intro hit
  have eq := (h.descriptor small hit).symm.trans zero
  rw [h.live.vacant k small (congrArg Prod.fst (Option.some.inj eq))] at hit
  cases hit

theorem free (cell : Slot.Cell b m a) (k : Nat) (small : k < cap) : a ∉ model.heads k :=
  h.absent (cell.side.zero 7) k small

theorem transport {id total : PAddr}
    (le : model.source.toNat ≤ id.toNat) (counter : Word n ListId.counter 8 id)
    (sum : Word n (totalPA base cap) 8 total)
    (header : ∀ {k}, k < cap → ∀ {off x}, Word m (field base k off) 8 x → off ∈ offsets →
      Word n (field base k off) 8 x)
    (keep : ∀ {a k}, k < cap → a ∈ model.heads k → Slot.Frame b a → Copy b m n a) :
    Buckets b n {model with source := id,amount := total} base cap :=
  ⟨⟨(h.live.advance le).positive,h.live.vacant,(h.live.advance le).below,h.live.unique⟩,
    counter,sum,fun j small => (h.bucket j small).transport (header small) (keep small)⟩

theorem insertAt {id total : PAddr}
    (room : model.tag k = 0 → model.source.toNat + 1 < 2^64)
    (label : id = if model.tag k = 0 then model.source else model.tag k)
    (counter : Word n ListId.counter 8 (Stock.insert model a k).source)
    (sum : Word n (totalPA base cap) 8 total)
    (here : Bucket b n base k id (a :: model.heads k))
    (other : ∀ {j}, j < cap → k ≠ j → Bucket b n base j (model.tag j) (model.heads j)) :
    Buckets b n {Stock.insert model a k with amount := total} base cap := by
  have live := h.live.insert a k room
  refine ⟨⟨live.positive,live.vacant,live.below,live.unique⟩,counter,sum,?_⟩
  intro j hj
  by_cases eq : k = j
  · subst j; simpa only [Stock.insert,ite_true,true_and,label] using here
  simpa only [Stock.insert,eq,false_and,ite_false] using other hj eq

end Buckets
end M0.Runtime.Kspace.Pool.Detach
