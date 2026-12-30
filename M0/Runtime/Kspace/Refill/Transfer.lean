import M0.Runtime.Kspace.Refill.Account.Client
import M0.Runtime.Kspace.Pool.Transfer.Pools.State

/-! The boot workload starts with the actual residual global lists.
A transfer can mutate those lists and reserve additional IDs. Its
caller's stack, the page cache and the counter survive independently. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}

theorem Result.inventory (h : Result img b s t) (p : Plan b) (src : Source img b s)
    (cov : Descriptor.covered b) (ordinary : ¬ recursive b) :
    Pool.Success.Inventory b t.mem (current b) := by
  obtain ⟨u,v,w,issue,bal,progress⟩ := h.trace
  rw [Progress,ite_eq_right ordinary] at progress
  subst w
  obtain ⟨_,supply⟩ := src.supply
  obtain ⟨_,_,_,_,_,_,_,done⟩ := issue.trace
  have pub := issue.search.published p src.published
  rw [bal.mem]
  exact done.inventory pub.unique (Pool.Success.Inventory.initial p supply cov pub)

theorem transferReady (h : Result img b s t) (p : Plan b) (src : Source img b s)
    (cov : Descriptor.covered b) (ordinary : ¬ recursive b)
    (move : (inputs b).move = some true) :
    Pool.Transfer.Pools.Ready b (current b) t depth (order b) := by
  have receipt := h.receipt p src
  obtain ⟨u,v,w,issue,bal,progress⟩ := h.trace
  rw [Progress,ite_eq_right ordinary] at progress
  subst w
  have small : order b < 32 := Nat.lt_of_not_ge (fun hi => ordinary ⟨move,hi⟩)
  have stack : Pool.stack = Stack.addr depth := by decide +kernel
  have args := issue.args bal move
  rw [stack] at args
  refine ⟨args,small,⟨by decide +kernel,by decide +kernel,?_⟩,receipt.stack.space,
    receipt.stored,receipt.localEmpty,?_,?_,?_,receipt.unique⟩
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 64 small) 240) (by decide +kernel)
  · have track := issue.search.track src
    rw [bal.mem]
    exact ⟨issue.keep track.beginAt,issue.keep track.endAt⟩
  · have code := issue.search.dispatch h.linked
    rw [bal.mem]
    exact ⟨issue.keep code.destructor,issue.keep code.callback⟩
  exact h.inventory p src cov ordinary

theorem Result.client (h : Result img b s t) (p : Plan b) (src : Source img b s)
    (ordinary : ¬ recursive b) : ∃ r q, Client b r q (freeBefore b) t ∧
      t.regs.get 1 = Pool.BalanceCall.returnPC := by
  obtain ⟨u,v,w,issue,bal,progress⟩ := h.trace
  rw [Progress,ite_eq_right ordinary] at progress
  subst w
  exact issue.exactClient p src h.linked bal

variable {y : Pool.Transfer.Pools.View} {old : PAddr}

theorem Client.transferred (h : Client b r q old s)
    (out : Pool.Transfer.Pools.Post b (current b) s t depth y) : Client b r q old t :=
  ⟨h.caller.resume out.regs out.effect,h.frames.transfer out.effect,
    fun i => out.effect.has (h.slot i),out.keep h.counter (by decide +kernel),
    out.keep h.cpu (by decide +kernel),out.keep h.borrowed (by decide +kernel),
    out.keep h.held (by decide +kernel),out.keep h.empty (by decide +kernel),
    out.keep h.locked (by decide +kernel)⟩

end M0.Runtime.Kspace.Refill
