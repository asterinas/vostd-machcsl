import M0.Runtime.Kspace.Pool.Detach.Preserve

/-! Relative placement of one split bucket. The counter can be on either
side of a CPU-local table, so only disjointness is used. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field header offsets totalPA)

structure Place (b : BootConfig) (x : PAddr) (i : Nat) (base : PAddr) (cap : Nat) : Prop where
  plan : Plan b
  table : Insertion.Table base cap
  valid : i < cap
  frame : Slot.Frame b x

namespace Place
variable {b : BootConfig} {x base : PAddr} {i cap : Nat} (l : Place b x i base cap)

include l

theorem descriptor : PushFront.Layout b x i :=
  PushFront.layout l.plan l.frame (Nat.lt_of_lt_of_le l.valid l.table.capacityOK)

theorem before (off : PAddr) (j : Nat) (ok : off ∈ offsets := by decide)
    (hi : j < 8 := by decide) :
    (field base i off).toNat + 8 ≤ (Slot.pa b x j).toNat :=
  Detach.before l.plan l.table l.valid l.frame off j ok hi

theorem below : (header base i).toNat + 32 ≤ (totalPA base cap).toNat := by
  rw [l.table.headerAt i l.valid,l.table.last]
  have := l.valid
  omega

theorem upper : (totalPA base cap).toNat + 8 ≤ (Slot.pa b x 0).toNat := by
  rw [l.table.last]
  have upper := l.table.below
  unfold Insertion.bytes at upper
  have high := l.frame.afterDataAt l.plan 0
  omega

theorem counter (j : Nat) (hj : j < 8 := by decide) :
    ListId.counter.toNat + 8 ≤ (Slot.pa b x j).toNat :=
  Nat.le_trans (show ListId.counter.toNat + 8 ≤ Input.Tail.apPA.toNat by decide +kernel)
    (l.frame.afterDataAt l.plan j hj)

theorem separate : apart (header base i) 16 ListId.counter 8 := by
  have h := l.table.counter
  have bound := l.valid
  rw [apart,l.table.headerAt i bound]
  unfold Insertion.bytes apart at h
  omega

end Place
end M0.Runtime.Kspace.Pool.Divide
