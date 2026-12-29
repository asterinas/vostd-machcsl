import M0.Runtime.Kspace.Pool.Miss.Return.Proof

/-! Transfer the original memory and restored pool frame to the first
instruction of the global fallback under the same translation token. -/
namespace M0.Runtime.Kspace.Pool.Miss.Return
open MachCSL M0.Early M0.Mapped Allocation Metadata.Borrow Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {r : RegMap}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s r) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s r t := by
  obtain ⟨t,steps,done⟩ := run h
  exact ⟨t,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ steps,done⟩

theorem valid (h : Ready s r) : (contract (GF := GF) cpu s r).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Kspace.Pool.Miss.Return
