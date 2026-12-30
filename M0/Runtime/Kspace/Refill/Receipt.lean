import M0.Runtime.Kspace.Refill.Depth
import M0.Runtime.Kspace.Pool.Transfer.Global.Stack

/-! Observations at the execution boundary, after all mandatory
oversized rejections. Only stack locations can change during descent.
In particular the stored allocator partition is still exact. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

def current (b : BootConfig) := Pool.Serve.current (model b) 3
def consumed (b : BootConfig) := Pool.Serve.consumed (model b) 3
def allocated (b : BootConfig) (pos : Nat) := Pool.Serve.allocated (model b) 3 pos

structure Receipt (b : BootConfig) (t : State) : Prop where
  stored : Pool.Stock.Stored b t.mem (current b)
  total : Word t.mem Buddy.totalPA 8 (inputs b).total
  bytes : (inputs b).total.toNat + consumed b = Drain.availableBytes b (Mapping.remaining b)
  unique : Pool.Success.Exclusive (current b)
  inside : ∀ pos, allocated b pos → Pool.Success.Covered (model b) pos
  remaining : ∀ pos, Pool.Success.Covered (current b) pos ↔
    Pool.Success.Covered (model b) pos ∧ ¬ allocated b pos
  granted : Pool.Serve.granted (model b) 3 →
    Insertion.Released b t.mem (Pool.Serve.block (model b) 3)
  interior : Pool.Serve.granted (model b) 3 →
    Pool.Split.Interior b t.mem (Pool.Serve.block (model b) 3) 3
  locked : Word t.mem buddyLockPA 4 1
  cpus : Word t.mem (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts)
  held : Word t.mem Pool.borrowPA 8 (-1)
  localEmpty : Cache.LocalEmpty t.mem
  pageCache : Word t.mem Cache.Enter.borrowPA 8 (-1) ∧ Word t.mem Cache.Enter.countPA 8 0
  stack : Framed t.mem
  deep : recursive b → Pool.Transfer.Args t Buddy.set (KA.localPool+8)
    (Pool.Transfer.down Pool.stack (levels b)) (order b - levels b)

variable {img : Image} {b : BootConfig} {s u v w t : State}

theorem Progress.stack (step : Progress b w t) : Writes w.mem t.mem initStackPA initStackSize := by
  unfold Progress at step
  split at step
  · exact step.writes
  · subst t; exact .refl ..

theorem Progress.stored (step : Progress b w t) (p : Plan b) {m : Lists.Model}
    (stock : Pool.Stock.Stored b w.mem m) : Pool.Stock.Stored b t.mem m :=
  ⟨Pool.Transfer.Global.stackBuckets p stock.toBuckets step.stack,fun frame away =>
    Lists.Copy.via p frame step.stack (by decide +kernel) (stock.outside frame away) (by decide)⟩

theorem Result.receipt (h : Result img b s t) (p : Plan b) (src : Source img b s) :
    Receipt b t := by
  obtain ⟨u,v,w,issue,balance,progress⟩ := h.trace
  obtain ⟨x,z,r,miss,look,_,ready,done⟩ := issue.trace
  have pub := issue.search.published p src.published
  obtain ⟨unique,inside,remaining⟩ := done.coverage pub.unique
  have size : (model b).amount.toNat = Drain.availableBytes b (Mapping.remaining b) :=
    Pool.Success.publishedAmount pub
  have intact : Writes v.mem t.mem initStackPA initStackSize := balance.mem ▸ progress.stack
  have keep {a n x} (old : Word u.mem a n x)
      (out : Pool.Success.Outside a n := by decide +kernel)
      (sep : apart initStackPA initStackSize a n := by decide +kernel) :
      Word t.mem a n x := intact.keep (issue.keep old out) sep
  obtain ⟨_,_,_,held,empty,borrow,_,_⟩ := issue.search.localState
  refine ⟨progress.stored p ?_,intact.keep done.total (by decide +kernel),done.bytes.trans size,
    unique,inside,remaining,?_,fun hit => Pool.Transfer.Global.stackInterior p
      (done.interior hit) intact,keep look.locked,keep (issue.search.cpu src),keep borrow,?_,
    ⟨keep held,keep empty⟩,issue.framed.keep intact.toShape,?_⟩
  · rw [balance.mem]; exact done.stored
  · intro hit
    have frame := (ready.hit hit).interior.frame
    refine (done.released hit).keep intact.toShape ?_
    intro j x word small
    exact intact.keep word (.inl (Nat.le_trans (by decide +kernel) (frame.afterDataAt p j small)))
  · have ok : ∀ i, apart initStackPA initStackSize (Cache.poolWordPA i) 8 := by decide +kernel
    exact fun i => intact.keep (issue.empty src h.linked i) (ok i)
  · intro active
    rw [Progress,ite_eq_left active] at progress
    exact progress.toArgs

end M0.Runtime.Kspace.Refill
