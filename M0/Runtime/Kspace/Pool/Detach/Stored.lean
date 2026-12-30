import M0.Runtime.Kspace.Pool.Detach.Preserve
import M0.Runtime.Kspace.Pool.Local.Update
import M0.Runtime.Kspace.Pool.Split.Interior

/-! A local hit removes the selected head, retaining its list ID for
future insertions. It preserves all global headers, global nodes and
unused interior descriptors. The byte debit is a later operation. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

namespace Post
variable {b : BootConfig} {s t : State} {req k : Nat} {a base : PAddr} {xs : List PAddr}
    {g l : Model} (post : Post b s t req k a xs (l.tag k) base) (p : Plan b)
    (ready : Ready b s req k a xs (l.tag k) base 18)
    (old : Local.Stored b s.mem base g l) (head : l.heads k = a :: xs)
include post p ready old head

theorem interior (prev : Split.Interior b s.mem a k) : Split.Interior b t.mem a k := by
  refine ⟨prev.toBlock,?_⟩
  intro z f lo hi
  have cell := prev.free f lo hi
  have diff : a ≠ z := fun eq => Nat.ne_of_lt lo (congrArg BitVec.toNat eq)
  have away : z ∉ xs := fun mem => old.absent (cell.side.zero 7) ready.small
    (head.symm ▸ List.mem_cons_of_mem _ mem)
  exact Lists.Copy.cell (post.unaffected p ready f diff away) cell

theorem stored (sep : apart (physical base) (Insertion.bytes 18) buddyListsPA buddyListBytes :=
    by decide +kernel) : Local.Stored b t.mem base g (Stock.pop l k) := by
  have keep {q x : PAddr} (word : Word s.mem q 8 x)
      (bounds : buddyListsPA.toNat ≤ q.toNat ∧ q.toNat+8 ≤ buddyListsPA.toNat+buddyListBytes) :
      Word t.mem q 8 x := by
    exact post.shared p ready word (by unfold apart at sep ⊢; omega)
      (Nat.le_trans bounds.2 (by decide +kernel))
  refine ⟨old.globalLive,old.localLive.pop k,old.shared,post.source p ready old.source,
    old.distinct,keep old.globalAmount (by decide +kernel),post.amount p ready old.localAmount,
    ?_,?_,?_⟩
  · intro i small
    refine (old.globalBucket i small).transport (fun word ok =>
      keep word (Lists.fieldBounds small ok)) ?_
    intro z hit f
    have away : z ∉ a :: xs := fun mem => old.separate small ready.small hit (head.symm ▸ mem)
    rw [List.mem_cons,not_or] at away
    intro j v w hj
    exact post.unaffected p ready f (Ne.symm away.1) away.2 w hj
  · intro i small
    by_cases eq : k = i
    · subst i
      simpa only [Stock.pop,ite_true,head,List.tail_cons] using post.bucket
    have other := post.otherAt p ready small eq (old.localBucket i small)
      (fun _ hit mem => eq (old.disjoint ready.small small (head.symm ▸ mem) hit))
    simpa only [Stock.pop,eq,ite_false] using other
  intro z f off far
  by_cases eq : a = z
  · subst z
    exact post.owned.tag
  apply post.outside p ready f eq (old.outside f off ?_)
  intro i small
  by_cases same : k = i
  · subst i
    have tail := far k small
    simp only [Stock.pop,ite_true,head,List.tail_cons] at tail
    rw [head,List.mem_cons]
    exact not_or.mpr ⟨Ne.symm eq,tail⟩
  simpa only [Stock.pop,same,ite_false] using far i small

end Post
end M0.Runtime.Kspace.Pool.Detach
