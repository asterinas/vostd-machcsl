import M0.Runtime.Kspace.Pool.LocalReturn.Proof

/-! Both outcomes restore all thirteen saved registers at an
arbitrary caller depth without touching the list or stack memory. -/
namespace M0.Runtime.Kspace.Pool.LocalReturn
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {r : RegMap}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (success : Bool) (h : Ready s r) :
    ∃ t, Binary.path phys K cpu cfg (entry success) (s.own cpu) (rows success)
      (jumpPc (r.get 1)) (t.own cpu) ∧ Post success s r t := by
  obtain ⟨t,steps,done⟩ := execute success h
  exact ⟨t,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ steps,done⟩

theorem valid (success : Bool) (h : Ready s r) :
    (contract (GF := GF) cpu success s r).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (execute success h)

end M0.Runtime.Kspace.Pool.LocalReturn
