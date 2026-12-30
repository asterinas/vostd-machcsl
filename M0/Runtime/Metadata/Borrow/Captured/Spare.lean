import M0.Runtime.Metadata.Borrow.Captured.Storage

/-! The cursor API describes only two remaining intervals. Later buddy
allocations can also use pages behind the DTB, or a high-memory
interval skipped by the early allocator. Keep every byte above the
low cursor, except the actual DTB and the prefix consumed in the high
interval. Firmware and kernel bytes are outside this guarantee. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Allocator Pools M0.Regions.Normalize

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

structure Spare (b : BootConfig) (s : Cursors) (r : FreeRAM) : Prop where
  high : (highStart (layoutFor b)).toNat ≤ s.high.tail.toNat
  free : ∀ p, s.low.tail.toNat ≤ p →
    (p < b.dtbStart ∨ b.dtbStart + b.dtbBytes ≤ p) →
    (p < (highStart (layoutFor b)).toNat ∨ s.high.tail.toNat ≤ p) → r.free p

variable {b : BootConfig} {s : Cursors} {r t : FreeRAM} {a : PAddr} {n : Nat}

theorem Spare.keep (h : Spare b s r)
    (f : ∀ p, s.low.tail.toNat ≤ p → r.free p → t.free p) : Spare b s t :=
  ⟨h.high,fun p lo dt hi => f p lo (h.free p lo dt hi)⟩

private theorem advance {c : Cursor} (fit : c.tail.toNat + n ≤ c.limit.toNat) :
    (c.advance c.tail n).tail.toNat = c.tail.toNat + n := by
  have := c.limit.isLt
  rw [Cursor.advance,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Spare.step (h : Spare b s r) (hit : (s.step n).1 = some a) :
    Spare b (s.step n).2 (r.takeRange a n) := by
  have lower := h.high
  by_cases low : s.low.tail.toNat + n ≤ s.low.limit.toNat
  · rw [Cursors.stepLow low] at hit ⊢
    cases Option.some.inj hit
    refine ⟨lower,?_⟩
    intro p lo dt hi
    change (s.low.advance s.low.tail n).tail.toNat ≤ p at lo
    rw [advance low] at lo
    exact ⟨h.free p (by omega) dt hi,Or.inr lo⟩
  by_cases high : s.high.tail.toNat + n ≤ s.high.limit.toNat
  · rw [Cursors.stepHigh (Nat.lt_of_not_le low) high] at hit ⊢
    cases Option.some.inj hit
    have eq := advance high
    constructor
    · change _ ≤ (s.high.advance s.high.tail n).tail.toNat
      omega
    intro p lo dt hi
    change _ ∨ (s.high.advance s.high.tail n).tail.toNat ≤ p at hi
    exact ⟨h.free p lo dt (by omega),by omega⟩
  rw [Cursors.stepFail (Nat.lt_of_not_le low) (Nat.lt_of_not_le high)] at hit
  cases hit

end M0.Runtime.Metadata.Borrow.Captured
