import M0.Runtime.Kspace.Refill.Account.Client
import M0.Runtime.Kspace.Refill.Delivery
import M0.Runtime.Kspace.Cache.Batch.Partition

/-! The cache returns one page from a batch of eight. Redistribution
changes neither the exact counter nor the amount debited by the caller.
The other seven pages are still free in the CPU-local page cache. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

variable {b : BootConfig} {r q : RegMap} {s t : State} {total : PAddr}

def freeAfter (b : BootConfig) := if Refill.granted b then freeBefore b - 4096 else freeBefore b

theorem Delivered.counter (h : Delivered b r q s t (freeBefore b) total) :
    Word t.mem Feed.counter 8 (freeAfter b) := h.cache.2.2

theorem consumed_eq (b : BootConfig) : consumed b = if Refill.granted b then 32768 else 0 := rfl

theorem Receipt.debit {u : State} {img : Image} (receipt : Receipt b u)
    (src : Source img b s) :
    (freeAfter b).toNat + (if Refill.granted b then 4096 else 0) =
      Drain.availableBytes b (Mapping.remaining b) := by
  have bytes := receipt.bytes
  have exactSize : (freeBefore b).toNat = Drain.availableBytes b (Mapping.remaining b) :=
    src.published.exactSize
  by_cases hit : Refill.granted b
  · have consumed : consumed b = 32768 := by
      rw [consumed_eq,ite_eq_left hit]
    rw [freeAfter,ite_eq_left hit,ite_eq_left hit]
    rw [consumed] at bytes
    have le : (4096 : PAddr) ≤ freeBefore b := by
      rw [BitVec.le_def]
      change 4096 ≤ _
      omega
    rw [BitVec.toNat_sub_of_le le,show (4096 : PAddr).toNat = 4096 from rfl]
    omega
  rw [freeAfter,ite_eq_right hit,ite_eq_right hit,Nat.add_zero,exactSize]

theorem Receipt.available {u : State} {img : Image} (receipt : Receipt b u)
    (src : Source img b s) :
    (freeAfter b).toNat = (inputs b).total.toNat + (if Refill.granted b then 7*4096 else 0) := by
  have net := receipt.debit src
  have amount := receipt.bytes
  rw [consumed_eq] at amount
  by_cases hit : Refill.granted b
  · rw [ite_eq_left hit] at net amount ⊢
    omega
  rw [ite_eq_right hit] at net amount ⊢
  omega

/-- The eight pages removed from the global pool consist precisely of
one returned page and seven distinct cache entries. -/
theorem Receipt.batch {u : State} (receipt : Receipt b u) (pos : Nat) :
    allocated b pos ↔ Refill.granted b ∧ ∃ i,
      let page := fun j => (Lists.Block.mk (Cache.Batch.page (block b) j) 0).contains pos
      page i ∧ ∀ j, page j → i = j := by
  constructor
  · rintro ⟨hit,inside⟩
    have data := (receipt.interior hit).toBlock
    obtain ⟨i,member⟩ := (Cache.Batch.partition data pos).mp inside
    exact ⟨hit,i,member,fun _ other => Cache.Batch.unique data member other⟩
  rintro ⟨hit,i,inside,_⟩
  exact ⟨hit,(Cache.Batch.partition (receipt.interior hit).toBlock pos).mpr ⟨i,inside⟩⟩

end M0.Runtime.Kspace.Refill
