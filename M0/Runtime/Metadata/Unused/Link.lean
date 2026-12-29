import M0.Runtime.Metadata.Unused.Proof
import M0.Runtime.Metadata.Scan.Link

/-! Select any nonempty difference produced by the scan. Recover the
live sentinel for the first atomic claim from the previous descriptor
initialization and the stack-only footprint of the constructor. -/
namespace M0.Runtime.Metadata.Unused
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open Scan (Interval model)

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

variable {s t : State} {b : BootConfig} {c : Pools.Cursors} {i : Scan.Item}
    {r : FreeRAM} {x : Interval} {a : PAddr}

theorem ready (p : Plan b) (supply : Captured.Supply b c r)
    (inputs : Scan.Inputs (model b c) s.mem) (called : Scan.Called (model b c) i s) :
    Ready b ((model b c).piece i) s :=
  ⟨called.sp,called.result,called.lo,called.hi,inputs.space,inputs.published,
   Scan.bounds p supply i called.valid,Scan.Interval.positive called.valid⟩

variable {q : SegmentKind} {dst : PAddr}

theorem PostAt.cell (post : PostAt q dst b x s t) (p : Plan b) (frame : Slot.Frame b a)
    (old : Slot.Cell b s.mem a) : Slot.Cell b t.mem a :=
  old.keep post.writes (frame.below p)

theorem PostAt.claim (post : PostAt q dst b x s t) (p : Plan b) (old : Slot.Cell b s.mem x.lo) :
    Claim.Ready .first t (Slot.va x.lo 5) (Slot.pa b x.lo 5) :=
  ⟨post.addr,post.sentinel,(post.cell p post.frame old).unused⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready b x s) :
    (contract (GF := GF) cpu b x s).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.Unused
