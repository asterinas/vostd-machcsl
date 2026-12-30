import M0.Runtime.Kspace.Pool.GlobalSearch.Spec

/-! Relate the search over 64-bit counters to the actual intrusive
lists. Frame addresses are distinct and below the RAM limit, so their
number fits the counter even when the bank and contents vary. -/
namespace M0.Runtime.Kspace.Pool.GlobalSearch
open MachCSL M0.Early Allocation FrameAllocator

variable {b : BootConfig} {model : Lists.Model} {req i : Nat} {m : Memory} {s : State}

theorem count_exact_of_chain (nodup : (model.heads i).Nodup)
    (chain : Lists.Chain b m i (model.tag i) 0 (model.heads i)) :
    (counts model i).toNat = (model.heads i).length := by
  have sub : model.heads i ⊆ (List.range b.limit.toNat).map (BitVec.ofNat 64) := by
    intro a mem
    obtain ⟨_,_,node⟩ := chain.get mem
    exact List.mem_map.mpr ⟨a.toNat,List.mem_range.mpr node.frame.upper,
      by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]⟩
  have length := nodup.length_le_of_subset sub
  rw [List.length_map,List.length_range] at length
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt length b.limit.isLt)

theorem count_exact_of_bucket (bucket : Lists.Bucket b m i (model.tag i) (model.heads i)) :
    (counts model i).toNat = (model.heads i).length :=
  count_exact_of_chain bucket.nodup bucket.chain

theorem count_exact (stored : Lists.Stored b m model) (small : i < 32) :
    (counts model i).toNat = (model.heads i).length :=
  count_exact_of_bucket (stored.bucket i small)

theorem selected_spec (model : Lists.Model) (small : req < 32) :
    Search.First (counts model) req 32 (selected model req) :=
  Search.first_spec (Nat.le_of_lt small)

theorem skipped_of_buckets
    (buckets : ∀ j, j < 32 → Lists.Bucket b m j (model.tag j) (model.heads j)) (small : req < 32)
    (lo : req ≤ i) (hi : i < selected model req) : model.heads i = [] := by
  have h := selected_spec model small
  apply List.length_eq_zero_iff.mp
  rw [← count_exact_of_bucket (buckets i (Nat.lt_of_lt_of_le hi h.upper)),h.skipped i lo hi]
  rfl

theorem selected_skipped (stored : Lists.Stored b m model) (small : req < 32)
    (lo : req ≤ i) (hi : i < selected model req) : model.heads i = [] :=
  skipped_of_buckets stored.bucket small lo hi

theorem selected_nonempty (small : req < 32) (hit : selected model req < 32) :
    model.heads (selected model req) ≠ [] := by
  intro empty
  apply (selected_spec model small).nonzero hit
  rw [counts,empty]
  rfl

theorem exhausted_iff (stored : Lists.Stored b m model) (small : req < 32) :
    selected model req = 32 ↔ ∀ i, req ≤ i → i < 32 → model.heads i = [] := by
  constructor
  · intro eq i lo hi
    exact selected_skipped stored small lo (by rw [eq]; exact hi)
  intro all
  have h := selected_spec model small
  exact Nat.le_antisymm h.upper (Nat.le_of_not_gt (fun hit =>
    selected_nonempty small hit (all _ h.lower hit)))

theorem Ready.search (h : Ready b model req s) :
    Search.Ready imageBank Buddy.set (counts model) req 32 s := by
  exact ⟨h.small,h.order,h.pool,fun i _ hi => ⟨Buddy.legalVA hi 16,(h.stored.bucket i hi).length⟩⟩

end M0.Runtime.Kspace.Pool.GlobalSearch
