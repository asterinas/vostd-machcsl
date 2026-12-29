import M0.Runtime.FrameAllocator.Lists.Transport
import M0.Runtime.FrameAllocator.PushChunk.Effects

/-! A push updates one header, modifies the new descriptor and, if
needed, updates the previous head's predecessor. Derive the common
invariant first, then instantiate it for the vacant path. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m n : Memory} {model : Model} {k : Nat}
    {a : PAddr} {s t : State}

namespace Stored

theorem update (h : Stored b m model) (small : k < 32)
    (source : Word n ListId.counter 8 (model.add a k).source)
    (amount : Word n totalPA 8 (model.add a k).amount)
    (current : Bucket b n k ((model.add a k).tag k) ((model.add a k).heads k))
    (fieldCopy : ∀ {j}, j < 32 → k ≠ j → ∀ {off x},
      Word m (field j off) 8 x → off ∈ [0,8,16,24] → Word n (field j off) 8 x)
    (other : ∀ {j l}, j < 32 → k ≠ j → l ∈ model.heads j → Slot.Frame b l → Copy b m n l)
    (outside : ∀ {l}, Slot.Frame b l → a ≠ l → Word m (Slot.pa b l 7) 8 0 →
      Word n (Slot.pa b l 7) 8 0) : Stored b n (model.add a k) := by
  refine ⟨h.issued.add a small,source,amount,?_,?_⟩
  · intro j ok
    by_cases eq : k = j
    · subst j; exact current
    simp only [Model.add,eq,false_and,ite_false]
    exact (h.bucket j ok).transport (fieldCopy ok eq) (fun hit => other ok eq hit)
  intro l frame off
  have miss := off k small
  simp only [Model.add,ite_true,List.mem_cons,not_or] at miss
  apply outside frame (Ne.symm miss.1)
  apply h.outside frame
  intro j ok
  by_cases same : k = j
  · subst j; exact miss.2
  simpa only [Model.add,ite_eq_right same] using off j ok

theorem insert (h : Stored b s.mem model) (p : Plan b)
    (frame : Slot.Frame b a) (small : k < 32) (aligned : a.toNat % Buddy.chunkBytes k = 0)
    (fresh : ∀ j, j < 32 → a ∉ model.heads j) (empty : model.heads k = [])
    (post : PushChunk.Post b s t a k model.source model.amount) :
    Stored b t.mem (model.add a k) := by
  have list := post.list
  refine h.update small ?_ list.amount ?_
    (fun {_} other diff {_ _} old ok => post.field p frame small other diff old ok) ?_ ?_
  · simpa only [Model.add,empty,ite_true] using list.counter
  · simp only [Model.add,empty,ite_true,and_self]
    exact ⟨list.head,list.tail,list.length,list.identity,by simp,
      ⟨⟨frame,aligned,list.first,list.second,list.order,list.ref,list.vtable,list.tag⟩,True.intro⟩⟩
  · intro j l ok _ hit valid i x old hi
    have ne : a ≠ l := by intro eq; subst l; exact fresh j ok hit
    exact post.descriptor p frame small valid ne old hi
  exact fun valid ne w => post.tag p frame small valid ne w

end Stored
end M0.Runtime.FrameAllocator.Lists
