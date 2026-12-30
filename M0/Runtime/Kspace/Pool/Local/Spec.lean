import M0.Runtime.FrameAllocator.Insertion.PoolSet
import M0.Runtime.Kspace.Pool.Stock.Stored

/-! Local and global free lists share a counter and a descriptor
array. A descriptor outside one pool may now have a nonzero list
ID from the other pool. A disjoint ID range is unnecessary. -/
namespace M0.Runtime.Kspace.Pool.Local
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open FrameAllocator.Insertion (Bucket totalPA field)
open Report (Word)

def empty (source : PAddr) : Model := {Model.initial with source := source}

structure Stored (b : BootConfig) (m : Memory) (base : PAddr) (g l : Model) : Prop where
  globalLive : Stock.Live g
  localLive : Stock.Live l 18
  shared : g.source = l.source
  source : Word m ListId.counter 8 g.source
  distinct : ∀ j k, j < 32 → k < 18 → g.tag j ≠ 0 → g.tag j ≠ l.tag k
  globalAmount : Word m PushFront.totalPA 8 g.amount
  localAmount : Word m (totalPA base 18) 8 l.amount
  globalBucket : ∀ k, k < 32 → Lists.Bucket b m k (g.tag k) (g.heads k)
  localBucket : ∀ k, k < 18 → Bucket b m base k (l.tag k) (l.heads k)
  outside : ∀ {a}, Slot.Frame b a → (∀ j, j < 32 → a ∉ g.heads j) →
    (∀ j, j < 18 → a ∉ l.heads j) → Word m (Slot.pa b a 7) 8 0

variable {b : BootConfig} {m : Memory} {base a : PAddr} {g l : Model}

theorem Stored.initial (old : Stock.Stored b m g)
    (headers : ∀ i, i < 18 → ∀ off, off ∈ Insertion.offsets → Word m (field base i off) 8 0)
    (total : Word m (totalPA base 18) 8 0) :
    Stored b m base g (empty g.source) := by
  have pos := old.live.positive
  refine ⟨old.live,⟨pos,fun _ _ _ => rfl,fun _ _ => pos,fun _ _ _ _ _ nz => False.elim (nz rfl)⟩,
    rfl,old.source,fun _ _ _ _ nz => nz,old.amount,total,old.bucket,?_,fun f away _ => old.outside f away⟩
  intro k small
  exact ⟨headers k small 0 (by decide),headers k small 8 (by decide),
    headers k small 16 (by decide),headers k small 24 (by decide),List.nodup_nil,True.intro⟩

namespace Stored
variable (h : Stored b m base g l)
theorem toBuckets (h : Stored b m base g l) : Detach.Buckets b m l base 18 :=
  ⟨h.localLive,h.shared ▸ h.source,h.localAmount,h.localBucket⟩

theorem toGlobal (h : Stored b m base g l) : Stock.Buckets b m g :=
  ⟨h.globalLive,h.source,h.globalAmount,h.globalBucket⟩

include h

theorem descriptor {k : Nat} (small : k < 18) (hit : a ∈ l.heads k) :
    Word m (Slot.pa b a 7) 8 (l.tag k) :=
  h.toBuckets.descriptor small hit

theorem globalDescriptor {k : Nat} (small : k < 32) (hit : a ∈ g.heads k) :
    Word m (Slot.pa b a 7) 8 (g.tag k) :=
  h.toGlobal.descriptor small hit

theorem separate {j k : Nat} (left : j < 32) (right : k < 18)
    (first : a ∈ g.heads j) (second : a ∈ l.heads k) : False := by
  have eq := (h.globalDescriptor left first).symm.trans (h.descriptor right second)
  refine h.distinct j k left right ?_ (congrArg Prod.fst (Option.some.inj eq))
  intro zero
  rw [h.globalLive.vacant j left zero] at first
  cases first

theorem fresh (frame : Slot.Frame b a) :
    ∃ id, Word m (Slot.pa b a 7) 8 id ∧ id.toNat < g.source.toNat := by
  by_cases glob : ∀ j, j < 32 → a ∉ g.heads j
  · by_cases loc : ∀ j, j < 18 → a ∉ l.heads j
    · exact ⟨0,h.outside frame glob loc,h.globalLive.positive⟩
    simp only [Classical.not_forall,Classical.not_not] at loc
    obtain ⟨k,hk,hit⟩ := loc
    exact ⟨_,h.descriptor hk hit,h.shared.symm ▸ h.localLive.below k hk⟩
  simp only [Classical.not_forall,Classical.not_not] at glob
  obtain ⟨k,hk,hit⟩ := glob
  exact ⟨_,h.globalDescriptor hk hit,h.globalLive.below k hk⟩

end Stored
end M0.Runtime.Kspace.Pool.Local
