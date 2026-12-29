import M0.Runtime.FrameAllocator.FirstLog.Code
import M0.Runtime.FrameAllocator.Context
import M0.Runtime.FrameAllocator.Submit.Spec
import M0.Runtime.FrameAllocator.Release.Preserve

/-! Between the first iterator step and the outer formatter the only
edits are to the boot stack and the device lock. The log record and
the iterator's continuation refer to the same first free interval. -/
namespace M0.Runtime.FrameAllocator.FirstLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

structure Post (b : BootConfig) (c : Cursors) (img : Image) (s t : State) : Prop where
  trace : ∃ q u, Submit.Post b c img s q ∧ Feed.Log.Post q u b.base KA.linked.physBase ∧
    WriteLog.Post u t b.base KA.linked.physBase
  stack : Framed t.mem
  ro : ReadOnly img t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Cursors) (img : Image) (s : State) : Binary.Contract GF where
  entry := Start.loopPC
  exitPC := KA.fmtWrite
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b c img s t⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.FirstLog
