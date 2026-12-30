import M0.Runtime.Kspace.Pool.Select.Spec
import M0.Runtime.Kspace.Pool.GlobalSearch.Proof

/-! Connect the hardware count reads to local list lengths without
assuming a fixed allocation schedule or availability of any bucket. -/
namespace M0.Runtime.Kspace.Pool.Select
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open GlobalSearch (counts)
open Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t : State} {g l : Model} {req k : Nat}

theorem first (l : Model) (small : req < 18) : Search.First (counts l) req 18 (selected l req) :=
  Search.first_spec (Nat.le_of_lt small)

theorem Ready.search (h : Ready b s g l req) :
    Search.Ready imageBank Local.primary (counts l) req 18 s :=
  ⟨h.small,h.order,h.pool,fun j _ bound =>
    ⟨Local.table.legalAt j bound 16,(h.stored.localBucket j bound).length⟩⟩

theorem Ready.post (h : Ready b s g l req)
    (res : Search.Post 18 (selected l req) s t) : Post b s t g l req := by
  have spec := first l h.small
  have stored : Local.Stored b t.mem Local.primary g l := by rw [res.mem]; exact h.stored
  refine ⟨res,stored,?_,?_⟩
  · intro j lo hi
    have bucket := stored.localBucket j (Nat.lt_of_lt_of_le hi spec.upper)
    have size := GlobalSearch.count_exact_of_chain (model := l) bucket.nodup bucket.chain
    apply List.length_eq_zero_iff.mp
    rw [← size,spec.skipped j lo hi]
    rfl
  intro small
  have bucket := stored.localBucket _ small
  cases atHead : l.heads (selected l req) with
  | nil =>
    apply False.elim (spec.nonzero small _)
    rw [GlobalSearch.counts,atHead]
    rfl
  | cons a xs =>
    rw [atHead] at bucket
    exact ⟨a,xs,atHead,(res.keeps 9 (by decide)).trans h.order,res.found small,
      (res.keeps 10 (by decide)).trans h.pool,spec.lower,small,bucket,Local.table⟩

end M0.Runtime.Kspace.Pool.Select
