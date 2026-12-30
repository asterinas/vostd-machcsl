import M0.Runtime.Kspace.Table.Replenish.Cycle
import M0.Runtime.Kspace.Table.Replenish.Cycle.Model

/-! Deterministic state of the table constructor after any number
of complete batches and the final partial batch. The output includes
the root bytes, the reverse list of owned child pages, the free RAM,
both buddy lists, the unspent cache and the allocation history. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

structure Output where
  page : Bytes
  cache : Cached.Inventory
  view : View
  history : Refill.History

def drained (inv : Cached.Inventory) (y : View) :=
  Cached.finish (Cached.received inv.pool (selected y) inv.count inv.used)

def last (i : Nat) (f : Bytes) (inv : Cached.Inventory) (y : View)
    (history : Refill.History) : Output :=
  ⟨Cached.finalPage f i (selected y),
    Cached.finalCache inv.pool (selected y) inv.count inv.used i,
    after y,history.take (selected y) 3⟩

def runFor (i : Nat) (f : Bytes) (inv : Cached.Inventory) (y : View)
    (history : Refill.History) : Nat → Output
  | 0 => ⟨f,inv,y,history⟩
  | k+1 => if i+8 < 512 then
      runFor (i+8) (Cached.filled f i (selected y)) (drained inv y)
        (after y) (history.take (selected y) 3) k
    else last i f inv y history

def output (i : Nat) (f : Bytes) (inv : Cached.Inventory) (y : View)
    (history : Refill.History) :=
  runFor i f inv y history (rounds i)

variable {i : Nat} {f : Bytes} {inv : Cached.Inventory} {y : View} {history : Refill.History}

theorem rounds_le (i : Nat) : rounds i ≤ 64 := by unfold rounds; omega

theorem rounds_more (hi : i+8 < 512) : rounds i = rounds (i+8) + 1 := by
  unfold rounds
  omega

theorem rounds_last (hi : i < 512) (stop : 512 ≤ i+8) : rounds i = 1 := by
  unfold rounds
  omega

theorem output_more (hi : i+8 < 512) : output i f inv y history =
    output (i+8) (Cached.filled f i (selected y)) (drained inv y)
      (after y) (history.take (selected y) 3) := by
  unfold output
  rw [rounds_more hi,runFor,ite_eq_left hi]

theorem output_last (hi : i < 512) (stop : 512 ≤ i+8) :
    output i f inv y history = last i f inv y history := by
  unfold output
  rw [rounds_last hi stop,runFor,ite_eq_right (Nat.not_lt.mpr stop)]

end M0.Runtime.Kspace.Table.Replenish.Cycle
