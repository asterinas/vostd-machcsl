import M0.Runtime.Kspace.Cache.Request.Spec

/-! A caller may write anywhere disjoint from the current CPU word,
the free-byte counter and the cache object. Preserve only initialized
cache entries. Spare slots and inactive pages remain unconstrained. -/
namespace M0.Runtime.Kspace.Cache.Request
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer (Slots)
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u v : State} {a : PAddr}
variable {d : Nat} {old : PAddr} {xs : List PAddr} {m n : Memory} {q : RegMap}

def Separate (p : PAddr) (k : Nat) :=
  apart p k (KA.highPA KA.currentCpu) 4 ∧ apart p k Feed.counter 8 ∧
    apart p k (physical KA.frameCache) 112

instance (p : PAddr) (k : Nat) : Decidable (Separate p k) := by
  unfold Separate
  infer_instance

theorem Stock.keep {p k} (h : Stock m xs old) (store : Writes m n p k)
    (away : Separate p k := by decide +kernel) : Stock n xs old := by
  refine ⟨h.contents.keep ?_,store.keep h.cpu away.1,store.keep h.count away.2.1⟩
  intro q v word inside
  apply store.keep word
  have sep := away.2.2
  unfold Hit.InCache at inside
  unfold apart at sep ⊢
  omega

theorem Separate.below {p : PAddr} {k} (low : p.toNat + k ≤ initRoPA.toNat) : Separate p k :=
  ⟨.inl (Nat.le_trans low (by decide +kernel)),.inl (Nat.le_trans low (by decide +kernel)),
    .inl (Nat.le_trans low (by decide +kernel))⟩

theorem Separate.above {p : PAddr} {k} (high : Input.Tail.apPA.toNat ≤ p.toNat) : Separate p k :=
  ⟨.inr (Nat.le_trans (by decide +kernel) high),.inr (Nat.le_trans (by decide +kernel) high),
    .inr (Nat.le_trans (by decide +kernel) high)⟩

theorem Stock.pop {i : Fin 12} (h : Stock s.mem (xs ++ [a]) old)
    (post : Hit.Post q s t i a old) (rest : Hit.Contents t.mem xs) :
    Stock t.mem xs (old-4096) :=
  ⟨rest,post.keep h.cpu (by unfold Hit.Outside; decide +kernel),post.count⟩

end M0.Runtime.Kspace.Cache.Request
