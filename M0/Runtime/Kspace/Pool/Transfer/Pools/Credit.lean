import M0.Runtime.Kspace.Pool.Transfer.Pools.Partition

/-! Inserting the first pending block transfers exactly its interval,
without overlapping a prior local block or a remaining global block. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Block)
open Buddy (chunkBytes)
open Success (Covered Exclusive)

variable {g m : Model} {x : View} {a : PAddr} {k n pos : Nat}

namespace Partition

theorem local_mem (m : Model) (a : PAddr) (k : Nat) (b : Block) :
    b.addr ∈ (Local.credit m a k).heads b.order ↔ b = ⟨a,k⟩ ∨ b.addr ∈ m.heads b.order := by
  have eq := Model.mem_iff m [⟨a,k⟩] b.addr b.order
  rw [List.mem_singleton] at eq
  exact eq

theorem local_covered (m : Model) (a : PAddr) (k pos : Nat) :
    Covered (Local.credit m a k) pos ↔ (Block.mk a k).contains pos ∨ Covered m pos := by
  constructor
  · rintro ⟨b,mem,hit⟩
    rcases (local_mem m a k b).mp mem with rfl | old
    · exact .inl hit
    exact .inr ⟨_,old,hit⟩
  rintro (first | ⟨b,mem,inside⟩)
  · exact ⟨⟨a,k⟩,(local_mem m a k _).mpr (.inl rfl),first⟩
  exact ⟨b,(local_mem m a k _).mpr (.inr mem),inside⟩

theorem credit (h : Partition g x) (head : x.pending = some ⟨a,k,n+1⟩)
    (long : 1 < n+1 → k = 17) (fits : (Pending.mk a k (n+1)).stop < 2^64) :
    Partition g (Pools.credit x a k) := by
  have moved (pos : Nat) := InFlight.credit (pos := pos) head long fits
  have inside {pos : Nat} (first : (Block.mk a k).contains pos) :=
    h.removed pos ((moved pos).1.mpr (.inl first))
  have here (pos : Nat) : Covered (Pools.credit x a k).l pos ↔
      (Block.mk a k).contains pos ∨ Covered x.l pos := local_covered x.l a k pos
  refine ⟨?_,?_,?_,?_⟩
  · intro left right pos l r lh rh
    rcases (local_mem x.l a k left).mp l with rfl | old
    · rcases (local_mem x.l a k right).mp r with rfl | prior
      · rfl
      exact False.elim ((inside lh).2 ⟨_,prior,rh⟩)
    rcases (local_mem x.l a k right).mp r with rfl | prior
    · exact False.elim ((inside rh).2 ⟨_,old,lh⟩)
    exact h.localUnique old prior lh rh
  · intro pos
    rw [h.cover,here,(moved pos).1,or_assoc]
    exact or_congr Iff.rfl or_left_comm
  · intro pos glob loc
    rcases (here pos).mp loc with first | old
    · exact (inside first).1 glob
    exact h.disjoint pos glob old
  intro pos flight
  have held := h.removed pos ((moved pos).1.mpr (.inr flight))
  exact ⟨held.1,fun loc => held.2 (((here pos).mp loc).resolve_left ((moved pos).2 flight))⟩

end Partition

end M0.Runtime.Kspace.Pool.Transfer.Pools
