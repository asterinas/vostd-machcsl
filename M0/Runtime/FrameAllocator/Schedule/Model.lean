import M0.Runtime.FrameAllocator.Iterator.Model
import M0.Runtime.FrameAllocator.Find.Spec

/-! Pure order of calls to add_memory. Keep the row, both sides
of the cut and the region itself so the same list can specify the
machine cursor and the submitted interval without a partial lookup. -/
namespace M0.Runtime.FrameAllocator
open MachCSL Metadata M0.Regions.Normalize
open Scan (Interval Side)

namespace Iterator

def bySide (p : Pair) (d : Interval) (k : Side) : List Item :=
  if (p.get k).nonempty then
    [⟨k,.left⟩,⟨k,.right⟩].filter fun i => (piece p d i).nonempty
  else []

def visits (p : Pair) (d : Interval) := bySide p d .left ++ bySide p d .right

end Iterator

namespace Schedule

structure Job where
  index : Nat
  region : Region
  item : Iterator.Item
  deriving DecidableEq

def pair (lo : Interval) (r : Region) := cut (source r) lo

def Job.value (job : Job) (lo hi : Interval) :=
  Iterator.piece (pair lo job.region) hi job.item

def chunk (lo hi : Interval) (j : Nat) (r : Region) : List Job :=
  if r.tag = 8 then (Iterator.visits (pair lo r) hi).map (Job.mk j r) else []

def collect (lo hi : Interval) : Nat → List Region → List Job
  | _, [] => []
  | j, r::rs => chunk lo hi j r ++ collect lo hi (j+1) rs

def pending (lo hi : Interval) (rs : List Region) (j : Nat) :=
  collect lo hi j (rs.drop j)

def all (lo hi : Interval) (rs : List Region) := pending lo hi rs 0

def following (lo hi : Interval) (rs : List Region) (job : Job) :=
  ((Iterator.successor (pair lo job.region) hi job.item).map (Job.mk job.index job.region)).or
    (pending lo hi rs (job.index+1)).head?

end Schedule
end M0.Runtime.FrameAllocator
