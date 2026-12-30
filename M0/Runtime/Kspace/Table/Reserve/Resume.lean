import M0.Runtime.Kspace.Table.Reserve.Spec
import M0.Runtime.Kspace.Table.Pages.Batch
import M0.Runtime.Kspace.Table.Boot.Constants
import M0.Runtime.Kspace.Cache.Refill.Resume.Spec
import M0.Runtime.Kspace.Pool.LocalTake.Boot

/-! Resuming the caller releases the local borrow, refills seven
slots and charges one page. The shared and local lists, descriptor
inventory and suspended page-table frame are outside those writes. -/
namespace M0.Runtime.Kspace.Cache.Refill.Resume.Post
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open M0.Runtime.Kspace.Table (Reserve Pages)
open Pool.Transfer.Pools (View)
open Pool.Success (Inventory)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s u t : State} {a old root z : PAddr} {hit : Bool}
    {img : Image} {y : View} {history : Kspace.Refill.History}
    (post : Post s u t old a hit)
include post

theorem fixed {q k v} (word : Word u.mem q k v)
    (borrow : apart Pool.borrowPA 8 q k := by decide +kernel)
    (outside : Complete.Outside q k := by unfold Complete.Outside; decide +kernel) :
    Word t.mem q k v := post.keep word borrow outside

theorem high {q k v} (word : Word u.mem q k v) (low : Input.Tail.apPA.toNat ≤ q.toNat) :
    Word t.mem q k v :=
  post.keep word (.inl (Nat.le_trans (by decide +kernel) low))
    ⟨.inl (Nat.le_trans (by decide +kernel) low),.inl (Nat.le_trans (by decide +kernel) low)⟩

theorem ro (prior : ReadOnly img u.mem) : ReadOnly img t.mem := by
  intro q k inside
  obtain ⟨lo,hi⟩ := Table.Boot.constantRange inside
  have gap {x n} (ok : apart x n initRoPA initRoSize := by decide +kernel) :
      apart x n q k := by
    unfold apart at *
    omega
  exact post.keep (prior inside) gap ⟨gap,gap⟩

theorem copy (p : Plan b) (frame : Slot.Frame b z) : Lists.Copy b u.mem t.mem z := by
  intro j v word valid
  exact post.high word (frame.afterDataAt p j valid)

theorem stored (p : Plan b) (pool : Reserve.Stored b u.mem y) : Reserve.Stored b t.mem y :=
  Reserve.Stored.transport pool
    (fun w range => post.keep w range.2.1 ⟨range.2.2.2,range.1.2.2.1.2.2⟩)
    (fun frame _ => post.copy p frame)
    (fun frame tag => post.copy p frame tag (by decide))

theorem reserve (p : Plan b) (ledger : Kspace.Refill.Ledger b y history)
    (away : Reserve.Away y root) (pool : Reserve.Stored b u.mem y)
    (glob : Inventory b u.mem y.g) (loc : Inventory b u.mem y.l)
    (size : Word u.mem buddySizePA 8 y.g.amount) (lock : Word u.mem buddyLockPA 4 0)
    (cpus : Word u.mem (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts)) :
    Reserve b t.mem root y history :=
  ⟨post.stored p pool,ledger,away,glob.copy (fun f _ => post.copy p f),
    loc.copy (fun f _ => post.copy p f),post.fixed size,post.fixed lock,post.released,
    post.fixed cpus⟩

theorem published (limits : Track.Published (Track.region b) u.mem) :
    Track.Published (Track.region b) t.mem :=
  ⟨post.fixed limits.beginAt,post.fixed limits.endAt⟩

theorem batch (yes : hit = true) : Hit.Contents t.mem (Hit.batch a 7) := by
  obtain ⟨_,v,_,done⟩ := post.trace
  have eq : v.regs.get 11 = a := (done.payload.symm.trans (post.payload yes))
  have slots := Hit.ofBatch done
  rwa [ite_eq_left yes,eq] at slots

theorem pages (yes : hit = true) (p : Plan b) (inside : Pool.Split.Interior b u.mem a 3)
    (cpu : Word u.mem (KA.highPA KA.currentCpu) 4 0)
    (limits : Track.Published (Track.region b) u.mem) (funds : 32768 ≤ old.toNat) :
    Pages b t.mem (Hit.batch a 7) (old - 4096) := by
  have left := post.count
  rw [ite_eq_left yes] at left
  refine Pages.ofBatch ⟨inside.toBlock,?_⟩ ?_
    ⟨post.batch yes,post.fixed cpu,left⟩ (post.published limits)
  · intro z frame lo hi
    exact Lists.Copy.cell (post.copy p frame) (inside.free frame lo hi)
  rw [BitVec.toNat_sub_of_le (by change 4096 ≤ old.toNat; omega)]
  change _ ≤ old.toNat - 4096
  omega

end M0.Runtime.Kspace.Cache.Refill.Resume.Post
