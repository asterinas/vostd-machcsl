import M0.Runtime.Kspace.Table.Boot.Completion

/-! On an interrupted constructor, identify the precise prefix of
initialized slots and account for every page removed before the call.
The current call has its own result and need not have succeeded. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Replenish.Cycle (runFor rounds)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {img : Image} {b : BootConfig} {s t : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32}

theorem stopBound (short : enough b ≠ true) : stopSlot b < 512 := by
  exact Replenish.Cycle.gapIndex (i := 263)
    (Replenish.Cycle.firstGap (b := b) (d := depth) (y := Refill.view b)
      (k := rounds 263) short).1

private theorem spent {i k : Nat} (hi : i + 8*k < 512) (f : Bytes) (inv : Cached.Inventory)
    (y : Pool.Transfer.Pools.View) (history : Refill.History) :
    (runFor i f inv y history k).history.bytes = history.bytes + 32768*k := by
  induction k generalizing i f inv y history with
  | zero => simp [runFor]
  | succ k ih =>
    rw [runFor,ite_eq_left (show i+8 < 512 by omega),ih (by omega)]
    have step : (history.take (Replenish.selected y) 3).bytes = history.bytes + 32768 := rfl
    omega

theorem Stopped.accounting (h : Stopped img b s t r a x)
    (hit : Refill.granted b) (short : enough b ≠ true) :
    let out := partialResult b r a
    out.history.bytes = (1 + (stopSlot b - 256)) * 4096 ∧
    out.cache.count.toNat + out.history.bytes = Drain.availableBytes b (Mapping.remaining b) := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,ex,_⟩ := h
  obtain ⟨_,_,reserve,_⟩ := ex.trace
  constructor
  · have size := spent (i := 263) (k := batches b) (stopBound short)
      (linked a) (inventory b r a) (Refill.view b) (Refill.History.first b)
    rw [partialResult,size,stopSlot]
    change Refill.consumed b + _ = _
    rw [Refill.consumed_eq,ite_eq_left hit]
    omega
  rw [ex.paid]
  exact reserve.ledger.bytes

end M0.Runtime.Kspace.Table.Boot
