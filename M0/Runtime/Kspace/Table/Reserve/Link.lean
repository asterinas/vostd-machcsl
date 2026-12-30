import M0.Runtime.Kspace.Refill.View
import M0.Runtime.Kspace.Table.Reserve.Effect
import M0.Runtime.Kspace.Table.Boot.Child
import M0.Runtime.Kspace.Table.Pages.Resume
import M0.Runtime.Kspace.Table.Pages.Batch

/-! Starting at the first dispatch, retain both free lists through the
root claim. Later requests use the same result for the saved caller
frame, the cache hit, the child claim and the release store. -/
namespace M0.Runtime.Kspace.Table.Reserve
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t : State} {m n : Memory} {root child a z q : PAddr}
    {d k : Nat} {y : View}
variable {img : Image} {u : State} {sp : PAddr} {x : BitVec 32}
    {xs : List PAddr} {old : PAddr} {l : BitVec 8}

theorem opened (h : Reserve b s.mem root y) (p : Plan b)
    (client : Boot.Client b s root sp x) (layout : Enter.Layout sp)
    (out : Boot.Opened b s t root sp x) : Reserve b t.mem root y := by
  obtain ⟨u,v,claim,clear,held⟩ := out.trace
  obtain ⟨w,z,_,guard,lock,_,rfl,_⟩ := held.trace
  have frame := client.ready.frame
  have low := Boot.rootBelow layout
  have afterClaim := h.claimed p frame (by rw [layout.first]; omega) claim
  rw [← clear.mem] at afterClaim
  have gp := (clear.keep 3 (by decide)).trans (Boot.retained p client claim).1
  have afterGuard := afterClaim.preempt p (guard.primary gp).2
  have afterLock := afterGuard.changeFlag p frame h.separate lock.writes (by decide)
  exact afterLock.stack p (Enter.setupWrites z root sp) low

theorem away {pos : PAddr} (ledger : Refill.Ledger b y) (used : Refill.allocated b pos.toNat) :
    Away y pos :=
  fun hit => ((ledger.remaining _).mp hit).2 used

theorem initial (p : Plan b) (cov : Descriptor.covered b) (src : Refill.Source img b u)
    (hit : Refill.granted b) (ordinary : ¬ Refill.recursive b)
    (client : Boot.Client b s (Refill.block b) sp x) (layout : Enter.Layout sp)
    (prior : Refill.Complete img b u s) (out : Boot.Opened b s t (Refill.block b) sp x) :
    Reserve b t.mem (Refill.block b) (Refill.view b) ∧
      ∀ a ∈ Cache.Hit.batch (Refill.block b) 7, Away (Refill.view b) a := by
  obtain ⟨_,result,post⟩ := prior
  rw [Refill.Outcome,ite_eq_right ordinary] at post
  obtain ⟨_,y,returned,lists,dispatch⟩ := post
  have first : Reserve b s.mem (Refill.block b) y := by
    rw [dispatch.mem]
    exact ofReturned p returned lists
      (away (pos := Refill.block b) lists.toLedger
        ⟨hit,Nat.le_refl _,Lists.Block.lt ⟨Refill.block b,3⟩⟩)
      (result.inventory p src cov ordinary)
  rw [← returned.view_eq p cov src result ordinary]
  refine ⟨first.opened p client layout out,?_⟩
  intro a inCache
  have shape : Pool.Split.Block b (Refill.block b) 3 :=
    (returned.receipt.interior hit).toBlock
  obtain ⟨lo,hi⟩ := Pages.pos shape (Nat.le_refl _) inCache
  apply away (pos := a) lists.toLedger
  refine ⟨hit,Nat.le_of_lt lo,?_⟩
  change a.toNat < (Refill.block b).toNat + 32768
  change a.toNat + 4096 ≤ (Refill.block b).toNat + 32768 at hi
  omega

theorem served {history : Refill.History} (h : Reserve b s.mem root y history) (p : Plan b) (low : 48 ≤ d)
    (serve : Served b s t d xs a old l) (parent : Slot.Frame b root)
    (free : Away y a) (effect : AllocEntry.Success.Effect b root a d t.mem u.mem) :
    Reserve b u.mem root y history :=
  (h.request p (serve.enough low) serve.post).acquired p serve.input.room (by omega)
    parent serve.input.frame free effect

end M0.Runtime.Kspace.Table.Reserve
