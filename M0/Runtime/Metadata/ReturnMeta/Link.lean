import M0.Runtime.Metadata.ReturnMeta.Proof

/-! Link the epilogue with any live boot translation token. -/
namespace M0.Runtime.Metadata.ReturnMeta
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open Scan (Interval)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {r : RegMap} {s : State} {x : Interval}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready r s x) :
    (contract (GF := GF) cpu r s x).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.ReturnMeta
