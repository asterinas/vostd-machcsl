import M0.Runtime.Kspace.Table.Replenish.Cycle.Root
import M0.Runtime.Kspace.Table.Boot.Series

/-! The boot allocation yielded one root and seven children. Append
the subsequent batches to that prefix. Exactly 257 pages are in use
by the constructed table. Seven more remain free in the CPU cache. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {r : FreeRAM} {out : Output} {s t : State}
    {img : Image} {regs : RegMap} {x : BitVec 32} {l : BitVec 8} {n : BitVec 16}
    {root : PAddr}

theorem Installed.boot {stop : Nat}
    (h : Installed b (Refill.block b) 263 (Boot.linked (Refill.block b))
      (Cached.finish (Cached.initial r (Refill.block b) (Refill.freeAfter b))) out stop)
    (start : 263 ≤ stop)
    (p : Plan b) (fund : Captured.Supply b (Mapping.remaining b) r) (cov : Descriptor.covered b)
    (receipt : Refill.Receipt b s) (hit : Refill.granted b) (ok : Boot.Writable (Refill.block b)) :
    RootPage b (Refill.block b) r out (stop - 256) := by
  let a := Refill.block b
  let first := Cached.initial r a (Refill.freeAfter b)
  have frame := (receipt.interior hit).toBlock
  have children : Children b a first.pool (Cached.pending a) := by
    refine ⟨Cached.separated frame,?_⟩
    intro z mem
    exact ⟨Cached.siblings p fund cov receipt hit ok.1 ok.2 z mem,
      (Cached.batchPage frame (List.mem_cons_of_mem _ mem)).1⟩
  have all : Installed b a 256 (fun _ => 0) first out stop :=
    Installed.prepend (j := 263) (xs := Cached.pending a) (post := Cached.finish first)
      h children (by rw [Cached.length]) start rfl rfl
  exact all.highHalf rfl rfl

theorem accounting {f : Bytes} {inv : Cached.Inventory} {y : View}
    (hit : Refill.granted b) (eq : out = output 263 f inv y (Refill.History.first b))
    (closed : Cached.Closed img b regs t root x l n out.cache out.view out.history) :
    out.cache.pending.length = 7 ∧ out.history.bytes = 264 * 4096 ∧
    out.cache.count.toNat + 257 * 4096 = Drain.availableBytes b (Mapping.remaining b) := by
  have sum := totals (i := 263) (by decide) f inv y (Refill.History.first b)
  have first : (Refill.History.first b).bytes = 32768 := by
    change Refill.consumed b = _
    rw [Refill.consumed_eq,ite_eq_left hit]
  rw [← eq,show rounds 263 = 32 by decide,first] at sum
  have funded := closed.funded
  unfold Cached.Funded at funded
  have exactSize := closed.reserve.ledger.bytes
  omega

end M0.Runtime.Kspace.Table.Replenish.Cycle
