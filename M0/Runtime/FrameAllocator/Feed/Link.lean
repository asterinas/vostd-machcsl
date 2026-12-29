import M0.Runtime.FrameAllocator.Feed.Proof

/-! Lift both instruction paths to a live translation context. The
second contract requires a completed return from the logger. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL M0.Early M0.Mapped Allocation Metadata.Borrow Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} {lo hi data table pc : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem Log.valid (h : Log.Ready s lo hi) :
    (Log.contract (GF := GF) cpu s lo hi).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (Log.run h)

theorem valid (h : Ready s lo hi data table pc) :
    (contract (GF := GF) cpu s lo hi data pc).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.FrameAllocator.Feed
