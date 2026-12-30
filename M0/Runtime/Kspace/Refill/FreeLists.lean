import M0.Runtime.Kspace.Refill.Return
import M0.Runtime.Kspace.Pool.Transfer.Pools.Conservation

/-! Relate both final buddy pools to the initial free intervals.
The initial eight pages are outside both pools. The CPU cache owns
seven of them only on a successful allocation. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}
open Pool.Transfer.Pools (View Exact Balanced Account Partition InFlight initial)
open Pool.Success (Exclusive Covered)

variable {y : View} {old : PAddr}

theorem Settlement.accounted (h : Settlement b s t y) (p : Plan b)
    (ok : Exact (current b) 32) : Balanced (current b) y := by
  unfold Settlement at h
  split at h
  · exact h.accounted p ok
  rw [h.2]
  exact ⟨ok,(Account.start ok).target,rfl⟩

theorem Settlement.partition (h : Settlement b s t y) (prev : Receipt b s) :
    Exclusive y.g ∧ Partition (current b) y ∧ y.pending = none := by
  unfold Settlement at h
  split at h
  · exact ⟨h.unique,h.partition,h.complete⟩
  rw [h.2]
  exact ⟨prev.unique,Partition.initial _,rfl⟩

/-- Bytes already issued to the caller and the exact set of addresses
that they occupy. This is independent of the transient CPU cache. -/
structure History where
  bytes : Nat
  removed : Nat → Prop

def History.first (b : BootConfig) : History := ⟨consumed b,allocated b⟩

def History.take (h : History) (a : PAddr) (k : Nat) : History :=
  ⟨h.bytes + Buddy.chunkBytes k,fun pos => h.removed pos ∨ (Lists.Block.mk a k).contains pos⟩

/-- The allocation history fixes these equations independently of any
later stack, cache or page-table writes. -/
structure Ledger (b : BootConfig) (y : View) (history : History := History.first b) : Prop where
  globalExact : Exact y.g 32
  localExact : Exact y.l 18
  bytes : y.g.amount.toNat + y.l.amount.toNat + history.bytes =
    Drain.availableBytes b (Mapping.remaining b)
  globalUnique : Exclusive y.g
  localUnique : Exclusive y.l
  remaining : ∀ pos, (Covered y.g pos ∨ Covered y.l pos) ↔
    Covered (model b) pos ∧ ¬ history.removed pos
  disjoint : ∀ pos, Covered y.g pos → ¬ Covered y.l pos

structure FreeLists (b : BootConfig) (t : State) (y : View) : Prop extends Ledger b y where
  stored : Pool.Local.Stored b t.mem Pool.Local.primary y.g y.l

theorem Returned.freeLists (h : Returned b s t y old) (p : Plan b)
    (ok : Exact (current b) 32) : FreeLists b t y := by
  obtain ⟨u,_,_,step,_⟩ := h.trace
  have total := step.accounted p ok
  obtain ⟨unique,part,done⟩ := step.partition h.receipt
  refine ⟨⟨total.source,total.target,?_,unique,part.localUnique,?_,part.disjoint⟩,h.stored p⟩
  · rw [total.total,current,Pool.Serve.current_amount]
    exact h.receipt.bytes
  intro pos
  have eq := part.cover pos
  rw [iff_false_intro (InFlight.clear done),or_false] at eq
  exact eq.symm.trans (h.receipt.remaining pos)

theorem Source.exactCurrent (src : Source img b s) (p : Plan b) (cov : Descriptor.covered b) :
    Exact (current b) 32 := by
  obtain ⟨_,supply⟩ := src.supply
  have before := Exact.boot (s := s) p supply cov src.published
  exact (before.debit (req := 3) (by decide)).1

end M0.Runtime.Kspace.Refill
