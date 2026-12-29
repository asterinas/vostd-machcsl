import M0.Runtime.FrameAllocator.Feed.Link
import M0.Runtime.FrameAllocator.WriteLog.Link

namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}
    {img : Image} {q : State} {lo hi : PAddr} {fresh : Bool}

/-- Materialize a log record and enter the shared formatter. This
holds for every interval selected by the iterator. -/
theorem enter (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (g : Feed.Globals img q.mem fresh)
    (args : Feed.Log.Ready q lo hi) :
    ∃ v, Feed.Log.Post q v lo hi ∧ Binary.path phys K cpu cfg Feed.Log.entry (q.own cpu)
      (code Feed.Log.sites ++ rows) KA.fmtWrite
      iprop(∃ t : State, ⌜Post v t lo hi⌝ ∗ t.own cpu) := by
  obtain ⟨v,step,record⟩ := Feed.Log.run args
  have log := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ step
  have call := valid cpu hc bank access (ready g record)
  unfold Binary.Contract.Valid at call
  dsimp only [contract] at call
  exact ⟨v,record,log.append call⟩

end M0.Runtime.FrameAllocator.WriteLog
