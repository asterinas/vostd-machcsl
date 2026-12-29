import M0.Runtime.Metadata.Borrow.Restore.Proof

namespace M0.Runtime.Metadata.Borrow.Restore
open MachCSL M0.Early M0.Mapped Allocation Iris

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {r : RegMap}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready r s) :
    (contract (GF := GF) cpu r s).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.Borrow.Restore
