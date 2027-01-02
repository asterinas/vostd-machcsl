import M0.Runtime.Kspace.Pool.Transfer.Global.Stack
import M0.Runtime.Kspace.Pool.Transfer.Global.Model
import M0.Runtime.Kspace.Pool.Local.Transport

/-! The local list headers and nodes survive a global allocation.
Retagging an empty global order cannot capture any local label,
because the two pools draw from the same monotonically growing source. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open FrameAllocator.Insertion (Table Bucket bytes offsets field totalPA)
open Serve (current)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def sync (g l : Model) : Model := {l with source := g.source}

variable {b : BootConfig} {g l : Model} {s t : State} {d req : Nat} {base : PAddr}
    {m n : Memory}

theorem buckets (old : Local.Stored b m base g l) : Stock.Buckets b m g :=
  ⟨old.globalLive,old.source,old.globalAmount,old.globalBucket⟩

theorem stackPair (p : Plan b) (table : Table base 18)
    (old : Local.Stored b m base g l) (edit : Writes m n initStackPA initStackSize) :
    Local.Stored b n base g l := by
  refine old.transport (stackBuckets p (buckets old) edit)
    (early edit old.localAmount (Nat.le_trans (by decide +kernel : initStackPA.toNat + initStackSize ≤ initRoPA.toNat)
      (by rw [table.last]; have := table.above; omega))) ?_
    (fun f => Lists.Copy.via p f edit)
  intro j small off x word ok
  exact early edit word (Nat.le_trans (by decide +kernel)
    (Nat.le_trans table.above (table.bounds small _ ok).1))

theorem Post.pair (post : Post b g d req s t) (h : Ready b g d req s)
    (table : Table base 18) (sep : apart (physical base) (bytes 18) buddyListsPA buddyListBytes)
    (old : Local.Stored b s.mem base g l) :
    Local.Stored b t.mem base (current g req) (sync (current g req) l) := by
  have change := h.advanced
  have step : l.source.toNat ≤ (current g req).source.toNat := old.shared ▸ change.monotone
  have shared {q : PAddr} (lo : (physical base).toNat ≤ q.toNat)
      (hi : q.toNat + 8 ≤ (totalPA base 18).toNat + 8) : Shared q 8 := by
    rw [table.last] at hi
    have counter := table.counter
    have below := table.below
    have above := table.above
    have gap : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
    unfold apart bytes at sep counter
    unfold bytes at below
    unfold Shared apart
    omega
  refine ⟨post.lists.live,old.localLive.advance step,rfl,post.lists.source,?_,post.lists.amount,
    post.keep old.localAmount (shared (by rw [table.last]; omega) (Nat.le_refl _)),
    post.lists.bucket,?_,fun f out loc => post.zero h.small f out
      (fun earlier => old.outside f earlier loc)⟩
  · intro i j hi hj nz
    change _ ≠ l.tag j
    rcases change.labels i with same | fresh
    · rw [same] at nz ⊢; exact old.distinct i j hi hj nz
    have bound := old.localLive.below j hj
    rw [← old.shared] at bound
    intro eq
    rw [eq] at fresh
    omega
  intro i small
  apply (old.localBucket i small).transport
  · intro off x word ok
    have bounds := table.bounds small off ok
    exact post.keep word (shared bounds.1 (by omega))
  intro y hit frame j x word valid
  have out : Outside g y := fun k hk member => old.separate hk small member hit
  have nz : l.tag i ≠ 0 := by
    intro e
    rw [old.localLive.vacant i small e] at hit
    cases hit
  exact post.copy frame out (.inl ⟨_,nz,old.descriptor small hit⟩) word valid

end M0.Runtime.Kspace.Pool.Transfer.Global
