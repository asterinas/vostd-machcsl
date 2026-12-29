import M0.Code.Advance
import M0.Runtime.FrameAllocator.Low.Spec
import M0.Runtime.Metadata.Steps

/-! Load the region and the low exclusion. The two code paths differ
in the selected lower bound of the right interval. -/
namespace M0.Runtime.FrameAllocator.Low
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow M0.Regions.Normalize
open Scan (Interval)
open PadIntegral (branch load move)
open Take (stack)
open Mark.Select (stop)

set_option maxHeartbeats 1550000
set_option maxRecDepth 65536

private def readOps := rv_ops% read
private def directOps := rv_ops% direct
private def laterOps := rv_ops% later

def fromStart (x : Region) (d : Interval) := d.hi.ult x.start
def rightPC (d : Interval) := if d.nonempty then maskPC true else emptyPC

def header (r : RegMap) (x : Region) (d : Interval) :=
  ((r.set 10 x.start).set 13 d.hi).set 18 x.start

def values (r : RegMap) (x : Region) (d : Interval) (first : Bool) :=
  let lower := if first then x.start else d.hi
  let q := ((r.set 10 x.start).set 13 d.hi).set 18 lower
  (((q.set 12 x.size).set 14 d.lo).set 12 (stop x)).set 24 (stop x)

def loaded (s : State) (x : Region) (d : Interval) : State :=
  ⟨values s.regs x d (fromStart x d),s.mem⟩

variable {n j : Nat} {x : Region} {d : Interval} {s : State}

private theorem first (h : Ready n j x d s) :
    Early.run entry s read imageBank =
      some (if fromStart x d then (rv_next% entry [4]) else laterPC,⟨header s.regs x d,s.mem⟩) := by
  have cond : bcond .BGEU d.hi x.start = !(fromStart x d) := rfl
  apply Instruction.link (ops := readOps) (by kernel_rfl)
  unfold readOps
  erw [load (op := .ld) (x := x.start) h.record.start (by
      change s.regs.get 25 + (-24) = _
      rw [h.regs.nextRow,Mark.Select.back]),
    load (op := .ld) (x := d.hi) h.hi (by exact congrArg (·+40) h.regs.sp),
    move x.start,branch (dest := laterPC) _ (by decide +kernel) (by exact cond) (by kernel_rfl)]
  cases fromStart x d <;> rfl

private theorem fields (h : Ready n j x d s) (useStart : Bool) :
    Early.run (if useStart then (rv_next% entry [4]) else laterPC) ⟨header s.regs x d,s.mem⟩
      (if useStart then direct else later) imageBank =
      some (rightPC d,⟨values s.regs x d useStart,s.mem⟩) := by
  have place : s.regs.get 25 + (-16) = Mark.cursor j + 8 := by
    rw [h.regs.nextRow,Mark.Select.before]
  have size : x.size + x.start = stop x := BitVec.add_comm _ _
  cases useStart
  · have cond : bcond .BLTU d.lo d.hi = d.nonempty := rfl
    apply Instruction.link (ops := laterOps) (by kernel_rfl)
    unfold laterOps
    erw [move d.hi,load (op := .ld) (x := x.size) h.record.size (by exact place),
      load (op := .ld) (x := d.lo) h.lo (by exact congrArg (·+32) h.regs.sp),
      Segment.add (stop x) (by exact size),move (stop x),
      branch (dest := maskPC true) _ (by decide +kernel) (by exact cond) (by kernel_rfl)]
    unfold header
    erw [RegMap.set_set_same]
    rfl
  have cond : bcond .BGEU d.lo d.hi = !d.nonempty := rfl
  apply Instruction.link (ops := directOps) (by kernel_rfl)
  unfold directOps
  erw [load (op := .ld) (x := x.size) h.record.size (by exact place),
    load (op := .ld) (x := d.lo) h.lo (by exact congrArg (·+32) h.regs.sp),
    Segment.add (stop x) (by exact size),move (stop x),
    branch (dest := emptyPC) _ (by decide +kernel) (by exact cond) (by kernel_rfl)]
  unfold rightPC
  cases d.nonempty <;> rfl

theorem loadedRun (h : Ready n j x d s) :
    Route gather entry s (rightPC d) (loaded s x d) := by
  refine (Route.exactRun (first h)).append ((Route.exactRun (fields h (fromStart x d))).grow ?_)
  split
  · exact fun _ hit => List.mem_append_left _ hit
  exact fun _ hit => List.mem_append_right _ hit

end M0.Runtime.FrameAllocator.Low
