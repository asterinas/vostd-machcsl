import M0.Runtime.Kspace.Pool.Save.Proof

/-! Carry the live translation resource through the pool prologue.
The next instruction reads the borrow flag at the address in s5. -/
namespace M0.Runtime.Kspace.Pool.Save
open MachCSL M0.Early M0.Mapped Allocation Metadata.Borrow Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t := by
  obtain ⟨t,steps,done⟩ := run h
  exact ⟨t,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ steps,done⟩

theorem valid (h : Ready s) : (contract (GF := GF) cpu s).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Kspace.Pool.Save
