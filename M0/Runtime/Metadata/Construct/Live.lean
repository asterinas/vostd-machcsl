import M0.Runtime.Metadata.Construct.Spec
import M0.Runtime.Metadata.Unused.Link
import M0.Runtime.Metadata.Fill.Link

/-! Register facts at the counter setup and at each loop header.
The termination test and the cursor advance are independent of the
descriptor contents and of the translation resource. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early Allocation Borrow
open Scan (Interval)
open FrameMeta (metaSP)

structure Fixed (q : SegmentKind) (dst : PAddr) (r : RegMap) : Prop where
  sp : r.get 2 = Unused.sp
  result : r.get 10 = dst
  bound : r.get 14 = Unused.limitBase q
  start : r.get 15 = Unused.startBase q
  metaBase : r.get 9 = Setup.metaBase
  table : r.get 17 = q.vtable
  one : r.get 16 = 1

structure First (q : SegmentKind) (dst : PAddr) (x : Interval) (s : State) : Prop extends Fixed q dst s.regs where
  lo : s.regs.get 11 = x.lo
  hi : s.regs.get 12 = x.hi
  mask : s.regs.get 13 = 4095
  descriptor : s.regs.get 5 = Unused.cursor x.lo
  increment : s.regs.get 29 = Fill.increment
  space : Walk.StackSpace s.mem

structure Counter (q : SegmentKind) (dst : PAddr) (x : Interval) (r : RegMap) : Prop extends Fixed q dst r where
  base : r.get 19 = x.lo
  page : r.get 5 = 4096

structure Counted (q : SegmentKind) (dst : PAddr) (x : Interval) (r : RegMap) : Prop extends Counter q dst x r where
  lo : r.get 11 = x.lo
  nextFrame : r.get 12 = frame x 1
  count : r.get 7 = remaining x 1

structure Live (q : SegmentKind) (dst : PAddr) (x : Interval) (i : Nat) (r : RegMap) : Prop extends Counter q dst x r where
  frameAt : r.get 6 = frame x i
  count : r.get 7 = remaining x i
  ahead : r.get 29 = frame x (i+1)
  sentinel : r.get 11 = -1

structure Claimed (q : SegmentKind) (dst : PAddr) (x : Interval) (i : Nat) (r : RegMap) : Prop extends Counter q dst x r where
  frameAt : r.get 6 = frame x i
  count : r.get 7 = remaining x i
  ahead : r.get 28 = frame x (i+1)
  sentinel : r.get 11 = -1

theorem first {q : SegmentKind} {dst : PAddr} {b : BootConfig} {x : Interval} {s u t : State}
    (space : Walk.StackSpace s.mem) (entry : Unused.PostAt q dst b x s u)
    (claim : Fill.PostAt q .first b u t x.lo) : First q dst x t := by
  refine ⟨⟨?_,?_,?_,?_,?_,claim.table,claim.one⟩,?_,?_,?_,?_,?_,
    fun hit => claim.writes.has (entry.writes.has (space hit))⟩
  all_goals rw [claim.regs]
  · exact entry.spAt
  · exact entry.result
  · exact entry.bound
  · exact entry.start
  · exact entry.metaBase
  · exact entry.lo
  · exact entry.hi
  · exact entry.mask
  · exact entry.descriptor
  rfl

end M0.Runtime.Metadata.Construct
