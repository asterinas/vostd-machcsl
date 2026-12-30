import M0.Runtime.Kspace.Pool.LocalTake.Spec
import M0.Runtime.Kspace.Pool.Transfer.Pools.Account
import M0.Runtime.Kspace.Pool.Transfer.Pools.Allocate
import M0.Runtime.Kspace.Pool.Success.Retained

/-! Exact bounds and byte ownership after one allocation from a local
pool, at any depth and any supported order. No hypothesis on available
local bytes is needed once a nonempty bucket has been selected. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Block)
open Transfer.Pools (Exact)
open Success (Covered Exclusive Coverage Inventory Unlisted)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- The reusable part of the two-pool ledger. -/
structure Account (g l : Model) : Prop where
  globalExact : Exact g 32
  localExact : Exact l 18
  globalUnique : Exclusive g
  localUnique : Exclusive l
  disjoint : ∀ pos, Covered g pos → ¬ Covered l pos

/-- One allocation removes exactly the requested physical interval.
The larger right halves stay on the local lists. -/
structure Change (g l : Model) (req k : Nat) (a : PAddr) : Prop where
  account : Account (globalAfter g l req k a) (result l req k a)
  coverage : Coverage l (result l req k a) a req
  bytes : (result l req k a).amount.toNat + Buddy.chunkBytes req = l.amount.toNat
  remaining : ∀ pos, (Covered (globalAfter g l req k a) pos ∨ Covered (result l req k a) pos) ↔
    (Covered g pos ∨ Covered l pos) ∧ ¬ (Block.mk a req).contains pos

structure Updated (b : BootConfig) (m : Memory) (g l : Model) (req k : Nat) (a : PAddr) : Prop
    extends Change g l req k a where
  inventory : Inventory b m (globalAfter g l req k a)
  localInventory : Inventory b m (result l req k a)

variable {b : BootConfig} {s t : State} {r : RegMap} {d req k : Nat}
    {a base y : PAddr} {xs : List PAddr} {g l : Model} {m : Memory}

theorem Ready.coverage (h : Ready b s r d req k a xs base g l) (unique : Exclusive l) :
    Coverage l (result l req k a) a req :=
  Coverage.take unique h.head (h.held.localBucket k h.detach.small).nodup h.interior.toBlock
    h.detach.bound h.detach.le

theorem Ready.change (h : Ready b s r d req k a xs base g l) (old : Account g l) :
    Change g l req k a := by
  have cov := h.coverage old.localUnique
  have exactG : Exact (globalAfter g l req k a) 32 := old.globalExact.move rfl rfl
  obtain ⟨exactL,bytes⟩ := old.localExact.take h.head h.detach.small h.detach.le
    (Nat.lt_of_le_of_lt h.detach.le h.detach.bound)
  refine ⟨⟨exactG,exactL,old.globalUnique,cov.unique,?_⟩,cov,bytes,?_⟩
  · intro pos glob loc
    exact old.disjoint pos glob ((cov.remaining pos).mp loc).1
  intro pos
  constructor
  · rintro (glob | loc)
    · exact ⟨.inl glob,fun inside => old.disjoint pos glob (cov.inside inside)⟩
    exact ⟨.inr ((cov.remaining pos).mp loc).1,((cov.remaining pos).mp loc).2⟩
  rintro ⟨glob | loc,out⟩
  · exact .inl glob
  exact .inr ((cov.remaining pos).mpr ⟨loc,out⟩)

theorem Change.outside (c : Change g l req k a) (outside : ¬ Covered l y.toNat) :
    Unlisted (result l req k a) y :=
  Transfer.Pools.absent fun hit => outside ((c.coverage.remaining _).mp hit).1

namespace Post
variable (post : Post b s t r d req k a base g l)
include post

theorem released (h : Ready b s r d req k a xs base g l) :
    Insertion.Released b t.mem a :=
  Insertion.Released.ofHead h.detach.bucket.chain.1 post.effect.toShape post.unused post.unlinked

theorem external (c : Change g l req k a) (frame : Slot.Frame b y)
    (out : ¬ Covered l y.toNat) : Lists.Copy b s.mem t.mem y := by
  intro j val word hj
  exact post.copy frame (Transfer.Pools.absent out) (.inr (c.outside out)) word hj

theorem update (h : Ready b s r d req k a xs base g l) (old : Account g l)
    (glob : Inventory b s.mem g) (loc : Inventory b s.mem l) :
    Updated b t.mem g l req k a := by
  have c := h.change old
  refine ⟨c,?_,loc.updateBy h.interior h.detach.bound c.coverage.unique ?_⟩
  · change Inventory b t.mem g
    exact glob.copy fun f hit => post.external c f (old.disjoint _ hit)
  intro z frame _ hit out j val word hj
  have diff : a ≠ z := by
    intro eq
    subst z
    exact ((c.coverage.remaining a.toNat).mp hit).2 ⟨Nat.le_refl _,Block.lt ⟨a,req⟩⟩
  exact post.copy frame (Success.Unlisted.before out h.head diff) (.inr out) word hj

end Post
end M0.Runtime.Kspace.Pool.LocalTake
