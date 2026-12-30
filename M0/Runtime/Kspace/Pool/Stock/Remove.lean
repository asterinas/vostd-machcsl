import M0.Runtime.Kspace.Pool.Stock.Stored
import M0.Runtime.Kspace.Pool.Remove.Preserve

/-! The detached block is still owned. Removal clears its tag, but
the order's label and the global byte count stay in place. -/
namespace M0.Runtime.Kspace.Pool.Stock
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)

variable {b : BootConfig} {s t : State} {req k : Nat} {a : PAddr}
    {xs : List PAddr} {model : Model}

theorem Buckets.remove (h : Buckets b s.mem model) (p : Plan b) (head : model.heads k = a :: xs)
    (ready : Remove.Ready b s req k a xs (model.tag k))
    (post : Remove.Post b s t req k a xs (model.tag k)) :
    Buckets b t.mem (pop model k) := by
  refine ⟨h.live.pop k,post.early p ready h.source,post.amount p ready h.amount,?_⟩
  · intro j small
    by_cases diff : k = j
    · subst j
      simpa only [pop,ite_true,head,List.tail_cons] using post.bucket
    have other := post.otherAt p ready small diff (h.bucket j small)
      fun _ hit mem => diff (h.disjoint ready.small small (head.symm ▸ mem) hit)
    simpa only [pop,diff,ite_false] using other
theorem Stored.remove (h : Stored b s.mem model) (p : Plan b) (head : model.heads k = a :: xs)
    (ready : Remove.Ready b s req k a xs (model.tag k))
    (post : Remove.Post b s t req k a xs (model.tag k)) :
    Stored b t.mem (pop model k) := by
  refine ⟨h.toBuckets.remove p head ready post,?_⟩
  intro u frame out
  by_cases eq : a = u
  · subst u; exact post.owned.tag
  refine post.outside p ready frame eq (h.outside frame ?_)
  intro j small
  by_cases diff : k = j
  · subst j
    have tail := out k small
    simp only [pop,ite_true,head,List.tail_cons] at tail
    rw [head,List.mem_cons]
    exact not_or.mpr ⟨Ne.symm eq,tail⟩
  simpa only [pop,diff,ite_false] using out j small

end M0.Runtime.Kspace.Pool.Stock
