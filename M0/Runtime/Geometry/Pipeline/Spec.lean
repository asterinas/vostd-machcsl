import M0.Runtime.Geometry.Search.Complete
import M0.Runtime.Geometry.Selection.Calls

/-! Interface between the source table, the two normalizer passes and
allocator initialization. Each constraint is stated on the input. The
bound on emitted rows counts distinct cuts before coalescing. -/

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

structure Input (rs : List Region) (top : Nat) : Prop where
  count : rs.length ≤ 512
  fits : ∀ a ∈ rs, a.stop < 2^64
  positive : 0 < top
  endpt : top ∈ Search.cuts rs
  aligned : ∀ y ∈ Search.cuts rs, y % 4096 = 0
  room : (Search.pending rs 0 top).length ≤ 512

/-- Tag 8 must cover the address, with no covering input of higher
priority. Ties and overlapping usable ranges are permitted. -/
def Available (rs : List Region) (x : Nat) : Prop :=
  Extrema.usable rs x ∧ ∀ a ∈ rs, a.contains x → 8 ≤ a.tag.toNat

/-- Extra requirements for the allocator's resource theorem. The
instruction-level table scan works without a low pool. -/
structure Backing (rs : List Region) (top : Nat) (bank : RamBank) : Prop where
  inside : ∀ a ∈ rs, a.tag = 8 → bank.base ≤ a.start.toNat ∧ a.stop ≤ bank.limit
  low : ∃ x, x < top ∧ x < 2^32 ∧ Available rs x

/-- Store the source records over arbitrary uninitialized bytes. -/
def source (rs : List Region) (xs : Bytes) := emitAll 0 (count xs 0) rs

/-- A sequence of allocator requests is checked against the same input
records used by the normalizer. -/
def events (rs : List Region) (top : Nat) (requests : List Nat) :=
  ((Selection.vacant.select (Search.result rs top)).cursors.run requests).1

end M0.Runtime.Geometry.Pipeline
