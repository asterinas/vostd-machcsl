import M0.Runtime.Metadata.Mark.Select.Proof

namespace M0.Runtime.Metadata.Mark.Select
open MachCSL M0.Early M0.Mapped M0.Regions.Normalize Allocation Borrow Iris

variable {s : State} {j : Nat} {a : PAddr} {x : Region} {first : Bool}

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready j a x first s) :
    (contract (GF := GF) cpu j a x s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.Mark.Select
