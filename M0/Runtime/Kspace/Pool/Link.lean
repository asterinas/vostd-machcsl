import M0.Runtime.Kspace.Pool.Proof
import M0.Runtime.Kspace.Pool.Save.Link
import M0.Runtime.Kspace.Pool.Borrow.Link
import M0.Runtime.Kspace.Pool.Order.Link
import M0.Runtime.Kspace.Pool.Miss.Frame.Link
import M0.Runtime.Kspace.Pool.Miss.Search.Link
import M0.Runtime.Kspace.Pool.Miss.Return.Link

/-! Lift the repeated search and both stack frames to one mapped path. -/
namespace M0.Runtime.Kspace.Pool
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {s : State}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s) :
    (contract (GF := GF) cpu s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.Kspace.Pool
