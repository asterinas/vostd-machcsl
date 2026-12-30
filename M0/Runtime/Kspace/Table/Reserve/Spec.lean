import M0.Runtime.Kspace.Table.Reserve.Cells
import M0.Runtime.Kspace.Refill.FreeLists

/-! The same pair of buddy pools survives every allocation satisfied
from the cache. The root descriptor is outside both pools throughout.
The cache borrow and free-byte counter belong to Pages. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)
open Report (Word)

structure Reserve (b : BootConfig) (m : Memory) (root : PAddr) (y : View)
    (history : Refill.History := Refill.History.first b) : Prop where
  stored : Reserve.Stored b m y
  ledger : Refill.Ledger b y history
  separate : Reserve.Away y root
  inventory : Pool.Success.Inventory b m y.g
  localInventory : Pool.Success.Inventory b m y.l
  globalSize : Word m buddySizePA 8 y.g.amount
  unlocked : Word m buddyLockPA 4 0
  borrow : Word m Pool.borrowPA 8 0
  cpus : Word m (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts)

namespace Reserve

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t : State} {m n : Memory} {root child a z q : PAddr}
    {d k : Nat} {y : View}

theorem total {history : Refill.History} (h : Reserve b m root y history) : Word m Buddy.totalPA 8 y.g.amount :=
  h.stored.globalAmount

theorem freeLists (h : Reserve b t.mem root y) : Refill.FreeLists b t y :=
  ⟨h.ledger,h.stored⟩

theorem ofReturned {old : PAddr} (p : Plan b) (h : Refill.Returned b s t y old)
    (lists : Refill.FreeLists b t y) (free : Away y root)
    (source : Pool.Success.Inventory b s.mem (Refill.current b)) :
    Reserve b t.mem root y := by
  obtain ⟨size,_,lock,borrow,_⟩ := h.published
  obtain ⟨u,_,_,step,out⟩ := h.trace
  have both : Pool.Success.Inventory b u.mem y.g ∧ Pool.Success.Inventory b u.mem y.l := by
    unfold Refill.Settlement at step
    split at step
    · exact ⟨step.inventory,step.localInventory⟩
    rw [step.1,step.2]
    exact ⟨source,fun _ _ _ hit => by cases hit⟩
  exact ⟨lists.stored,lists.toLedger,free,
    both.1.copy (fun f _ => out.copy p f),both.2.copy (fun f _ => out.copy p f),
    size,lock,borrow,h.cpus⟩

variable {history : Refill.History}

theorem move (h : Reserve b m root y history) (keep : Keep b y m n) : Reserve b n root y history :=
  ⟨keep.stored h.stored,h.ledger,h.separate,
    h.inventory.copy (fun f hit => keep.member f (.inl hit)),
    h.localInventory.copy (fun f hit => keep.member f (.inr hit)),
    keep.fixed h.globalSize (by decide +kernel),
    keep.fixed h.unlocked (by decide +kernel),keep.fixed h.borrow (by decide +kernel),
    keep.fixed h.cpus (by decide +kernel)⟩

theorem copy (h : Reserve b m root y history)
    (fixed : ∀ {q k v}, Word m q k v → Fixed q k → Word n q k v)
    (cells : ∀ {z}, Slot.Frame b z → Lists.Copy b m n z) : Reserve b n root y history :=
  h.move ⟨fixed,fun f _ => cells f,fun f old => cells f old (by decide)⟩

theorem stack (h : Reserve b m root y history) (p : Plan b) (w : Writes m n q k)
    (lo : q.toNat + k ≤ initRoPA.toNat) : Reserve b n root y history :=
  h.copy (fun word area => w.keep word (.inl (Nat.le_trans lo area.1)))
    (fun f => Lists.Copy.via p f w (Nat.le_trans lo (by decide +kernel)))

theorem preempt (h : Reserve b m root y history) (p : Plan b) (w : Writes m n preemptPA 4) :
    Reserve b n root y history :=
  h.copy (fun word area => w.keep word area.2.2.2) (fun f => Lists.Copy.via p f w)

theorem request {xs : List PAddr} {old : PAddr} (h : Reserve b s.mem root y history)
    (p : Plan b) (r : Cache.Request.Room d) (out : Cache.Request.Post s t d xs a old) :
    Reserve b t.mem root y history := by
  apply h.copy
  · intro q k v word area
    exact out.keep word ⟨.inl (Nat.le_trans r.below area.1),area.2.2.1⟩
  intro z f j v word hj
  have high := f.afterDataAt p j hj
  exact out.keep word ⟨.inl (Nat.le_trans r.below (Nat.le_trans (by decide +kernel) high)),
    .inl (Nat.le_trans (by decide +kernel) high),.inl (Nat.le_trans (by decide +kernel) high),
    .inl (Nat.le_trans (by decide +kernel) high)⟩

end Reserve
end M0.Runtime.Kspace.Table
