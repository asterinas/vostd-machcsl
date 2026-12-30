import M0.Runtime.Kspace.Table.Replenish.Receipt
import M0.Runtime.Kspace.Table.Replenish.LockedCollect
import M0.Runtime.Kspace.Table.Replenish.LocalHit.Collect

/-! Recover a single batch contract from the two allocation routes.
The choice of pool and success flag are fixed by the executed search. -/
namespace M0.Runtime.Kspace.Table.Replenish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
variable {history : Refill.History} {inv : Cached.Inventory} {y' : View}
    {prev : State} {value : PAddr}

theorem Balanced.recover (p : Plan b)
    (room : AllocEntry.Room d)
    (stay : (balance y d b.harts).move = none) (got : available y)
    (out : Balanced img b s w root d old y) :
    ∃ t r q, Prior img b s t root d old y r q ∧
      Recovered img b t w (selected y) d y (after y) := by
  obtain ⟨t,v,r,q,h,branch⟩ := out
  refine ⟨t,r,q,h,?_⟩
  by_cases hit : order y < 18
  · rw [ite_eq_left hit] at branch
    rw [balance,ite_eq_left hit] at stay
    rw [selected,after,ite_eq_left hit,ite_eq_left hit]
    exact LocalHit.collect room h branch.1 stay branch.2
  rw [ite_eq_right hit] at branch
  rw [balance,ite_eq_right hit] at stay
  rw [selected,after,ite_eq_right hit,ite_eq_right hit]
  exact Locked.collect p room h branch.1 stay branch.2 (Or.resolve_left got hit)

theorem Response.delivered
    (p : Plan b) (frame : Slot.Frame b root) (room : AllocEntry.Room d)
    (ledger : Refill.Ledger b y history)
    (budget : inv.count.toNat = y.g.amount.toNat + y.l.amount.toNat)
    (supply : Cached.Available b inv.pool y)
    (allowed : Admissible b d y) (out : Response img b s u root d inv.count y) :
    Receipt img b s u root (selected y) d inv y (after y) history := by
  obtain ⟨_,stay,got,lo,hi⟩ := allowed
  obtain ⟨w,balanced,resumed⟩ := out.stay stay
  obtain ⟨t,r,q,h,hold⟩ := balanced.recover p room stay got
  rw [decide_eq_true got] at resumed
  exact receipt p frame room ledger budget supply lo hi h hold resumed

end M0.Runtime.Kspace.Table.Replenish
