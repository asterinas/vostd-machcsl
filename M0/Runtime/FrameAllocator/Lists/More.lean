import M0.Runtime.FrameAllocator.Lists.Insert
import M0.Runtime.FrameAllocator.PushChunk.More.Effects

/-! Prepend to any nonempty bucket. In particular the previous head
and tail may be the same node, as in the first repeated order. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {model : Model} {k : Nat} {a prev : PAddr} {xs : List PAddr}
    {s t : State}

theorem Stored.more (h : Stored b s.mem model) (p : Plan b)
    (frame : Slot.Frame b a) (small : k < 32) (aligned : a.toNat % Buddy.chunkBytes k = 0)
    (fresh : ∀ j, j < 32 → a ∉ model.heads j) (head : model.heads k = prev :: xs)
    (post : PushChunk.More.Post b s t a k prev (model.tag k) (BitVec.ofNat 64 (xs.length+1))
      model.amount (back (prev::xs))) : Stored b t.mem (model.add a k) := by
  have list := h.bucket k small
  have member : prev ∈ model.heads k := head.symm ▸ List.mem_cons_self
  have ne {j l} (ok : j < 32) (hit : l ∈ model.heads j) : a ≠ l := by
    intro eq; subst l; exact fresh j ok hit
  have diff := ne small member
  have prior := h.frame small member
  have newList := post.list
  refine h.update small ?_ newList.total ?_
    (fun {_} other diff {_ _} old ok => post.field p frame small prior other diff old ok) ?_ ?_
  · simpa only [Model.add,head,List.cons_ne_nil,ite_false] using
      post.counter p frame small prior h.source
  · simp only [Model.add,head,ite_true,List.cons_ne_nil,and_false,ite_false]
    have miss := fresh k small
    rw [head] at list miss
    refine ⟨newList.head,newList.tail,?_,newList.id,List.nodup_cons.mpr ⟨miss,list.nodup⟩,
      ⟨⟨frame,aligned,post.first,newList.prev,post.order,post.ref,post.vtable,post.tag⟩,?_,?_⟩⟩
    · rw [List.length_cons,BitVec.ofNat_add]
      exact newList.length
    · exact list.chain.1.change post.second (fun old hi i =>
        post.priorField p frame small prior diff old hi i)
    refine list.chain.2.transport ?_
    intro l hit valid i x old hi
    have other : prev ≠ l := fun eq => (List.nodup_cons.mp list.nodup).1 (eq.symm ▸ hit)
    have apart : a ≠ l := fun eq => miss (List.mem_cons_of_mem _ (eq.symm ▸ hit))
    exact post.descriptor p frame small prior valid apart other old hi
  · intro j l ok orders hit valid i x old hi
    have other : prev ≠ l := by
      intro eq; subst l
      exact orders (h.disjoint small ok member hit)
    exact post.descriptor p frame small prior valid (ne ok hit) other old hi
  exact fun valid ne w => post.descriptorAt p frame small prior valid ne w (.inr (by decide))

end M0.Runtime.FrameAllocator.Lists
