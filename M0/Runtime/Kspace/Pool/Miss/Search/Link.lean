import M0.Runtime.Kspace.Pool.Miss.Search.Proof

/-! Lift the repeated probes to a mapped execution over the eighteen
distinct code windows. The caller keeps its translation resource. -/
namespace M0.Runtime.Kspace.Pool.Miss.Search
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t := by
  obtain ⟨t,route,done⟩ := run h
  exact ⟨t,route.path cpu hc bank access,done⟩

theorem valid (h : Ready s) : (contract (GF := GF) cpu s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.Kspace.Pool.Miss.Search
