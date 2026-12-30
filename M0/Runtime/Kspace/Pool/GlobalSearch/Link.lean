import M0.Runtime.Kspace.Pool.GlobalSearch.Proof
import M0.Runtime.Kspace.Pool.Search.Proof

/-! The caller supplies the live bucket representation. The generic
search checks all reads and leaves the list contents unchanged on both
the pop and the exhaustion branches. -/
namespace M0.Runtime.Kspace.Pool.GlobalSearch
open MachCSL M0.Early M0.Mapped Metadata Allocation FrameAllocator Iris

variable {b : BootConfig} {model : Lists.Model} {req : Nat} {s : State}

theorem run (h : Ready b model req s) :
    ∃ t, Route sites entry s (exitPC model req) t ∧ Post model req s t :=
  Search.run linked accept h.search (selected_spec model h.small)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready b model req s) :
    (contract (GF := GF) cpu model req s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.Kspace.Pool.GlobalSearch
