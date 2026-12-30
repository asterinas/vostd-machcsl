import M0.Runtime.Kspace.Table.Boot.Series
import M0.Runtime.Kspace.Table.Replenish.Cycle.Link
import M0.Runtime.Kspace.Table.Replenish.Cycle.Issue

/-! The first batch is special because the constructor takes its first
page for the root. After the seven child calls the next request has
the general empty-cache invariant, including the exact free RAM. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
open Iris.BI Iris.ProofMode
open Replenish.Cycle (output rounds issueRows)

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage} {z : State} {regs : RegMap}

def inventory (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  Cached.finish (Cached.initial r a (Refill.freeAfter b))

def result (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  output 263 (linked a) (inventory b r a) (Refill.view b) (Refill.History.first b)

def enough (b : BootConfig) := Replenish.Cycle.check b depth (Refill.view b) (rounds 263)

def resumedPC := rv_next% Next.entry [2]

theorem staged (p : Plan b) (cov : Descriptor.covered b)
    (ordinary : ¬ Refill.recursive b) (hit : Refill.granted b)
    (fund : Captured.Supply b (Mapping.remaining b) r)
    (src : Refill.Source img b z) (prior : Refill.Complete img b z s)
    (done : Called img b s t (Refill.block b) x) :
    ∃ regs, Cached.Exhausted img b regs t (Refill.block b) depth 263 x 4 7
      (linked (Refill.block b)) (inventory b r (Refill.block b)) (Refill.view b)
      (Refill.History.first b) ∧ Leave.exitPC regs = resumedPC ∧ regs.get 2 = Next.sp ∧ SegmentRegs b regs := by
  obtain ⟨_,_,post⟩ := prior
  rw [Refill.Outcome,ite_eq_right ordinary] at post
  obtain ⟨_,_,returned,_,_⟩ := post
  obtain ⟨_,v,regs,seg,_,_,iter,reserve,pages,ro,req⟩ := done.trace
  have invCount : (inventory b r (Refill.block b)).count = (Refill.inputs b).total := by
    change Cached.charge (Refill.freeAfter b) (Cached.pending (Refill.block b)).length = _
    rw [Cached.length,balance returned.receipt hit src]
  refine ⟨callerRegs regs,⟨⟨v,iter,reserve,by rw [invCount]; exact pages,ro,req⟩,?_,?_,?_,?_,done.cell⟩,?_,rfl,seg⟩
  · have clear := (Loop.cleared 256).afterFill (Cached.pending (Refill.block b))
    rw [Cached.length] at clear
    exact clear
  · rw [invCount]
    exact Nat.add_right_cancel (returned.receipt.bytes.trans reserve.ledger.bytes.symm)
  · exact Cached.Available.first (old := Refill.freeAfter b) p fund cov reserve.ledger
      (returned.receipt.interior hit).toBlock hit
  · simpa only [inventory,Cached.finish,Cached.initial,List.append_nil] using done.archive
  change jumpPc resumedPC = resumedPC
  decide +kernel

end M0.Runtime.Kspace.Table.Boot
