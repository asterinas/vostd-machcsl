import M0.Runtime.Metadata.Borrow.Capture.Proof

namespace M0.Runtime.Metadata.Borrow.Capture
open MachCSL M0.Early M0.Mapped Allocation Iris

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {p n : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s p n) (positive : n ≠ 0) :
    (contract (GF := GF) cpu s n).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (enter h positive)

end M0.Runtime.Metadata.Borrow.Capture
