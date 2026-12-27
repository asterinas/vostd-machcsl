import M0.Runtime.Pools
import M0.Memory.Allocator.Cursor
import M0.Memory.Regions.Normalize.Merge

/-! Cursor transitions for page-aligned requests measured in bytes.
Keep the size as a natural number so comparisons never wrap at 64 bits. -/

namespace M0.Runtime.Pools
open MachCSL M0.Allocator M0.Regions.Normalize

structure Cursors where
  low : Cursor
  high : Cursor

namespace Cursors

def ofTails (b : BootConfig) (lo hi : PAddr) : Cursors :=
  ⟨⟨lo,lowEnd (layoutFor b)⟩,⟨hi,highEnd (layoutFor b)⟩⟩

/-- A request occupies one contiguous range. Try the low pool first.
Failure leaves both cursors unchanged. -/
def step (s : Cursors) (n : Nat) : Option PAddr × Cursors :=
  if s.low.tail.toNat + n ≤ s.low.limit.toNat then
    (some s.low.tail,⟨s.low.advance s.low.tail n,s.high⟩)
  else if s.high.tail.toNat + n ≤ s.high.limit.toNat then
    (some s.high.tail,⟨s.low,s.high.advance s.high.tail n⟩)
  else (none,s)

variable {s : Cursors} {n : Nat}

theorem stepLow (fits : s.low.tail.toNat + n ≤ s.low.limit.toNat) :
    s.step n = (some s.low.tail,⟨s.low.advance s.low.tail n,s.high⟩) := by
  rw [step,ite_eq_left fits]

theorem stepHigh (short : s.low.limit.toNat < s.low.tail.toNat + n)
    (fits : s.high.tail.toNat + n ≤ s.high.limit.toNat) :
    s.step n = (some s.high.tail,⟨s.low,s.high.advance s.high.tail n⟩) := by
  rw [step,ite_eq_right (Nat.not_le_of_gt short),ite_eq_left fits]

theorem stepFail (lo : s.low.limit.toNat < s.low.tail.toNat + n)
    (hi : s.high.limit.toNat < s.high.tail.toNat + n) : s.step n = (none,s) := by
  rw [step,ite_eq_right (Nat.not_le_of_gt lo),ite_eq_right (Nat.not_le_of_gt hi)]

theorem failed (s : Cursors) (n : Nat) : (s.step n).1 = none ↔
    s.low.limit.toNat < s.low.tail.toNat + n ∧ s.high.limit.toNat < s.high.tail.toNat + n := by
  constructor
  · intro none
    unfold step at none
    split at none
    · contradiction
    split at none
    · contradiction
    omega
  · rintro ⟨lo,hi⟩
    rw [stepFail lo hi]

theorem unchanged (h : (s.step n).1 = none) : (s.step n).2 = s := by
  obtain ⟨lo,hi⟩ := (failed ..).mp h
  rw [stepFail lo hi]

end Cursors
end M0.Runtime.Pools
