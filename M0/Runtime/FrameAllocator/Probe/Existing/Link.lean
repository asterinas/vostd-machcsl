import M0.Runtime.FrameAllocator.Probe.Existing.Proof

namespace M0.Runtime.FrameAllocator.Probe.Existing
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1150000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s : State} {lo id : PAddr} {k : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem path (h : Ready b s lo k id) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      (route b lo k) exitPC (t.own cpu) ∧ Post s t := by
  obtain ⟨t,exec,out⟩ := inspect (rsw := rsw) cpu hc bank p cov ram h.toSearch h.current
  refine ⟨t,?_,out.keeps,out.writes⟩
  unfold route
  cases active : assigned b lo k
  · rw [active] at exec
    exact exec
  rw [active,target,ite_eq_left rfl,ite_eq_right h.nonzero] at exec
  rw [active] at out
  exact exec.append (Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw)
    _ _ _ _ _ (skip out))

theorem valid (h : Ready b s lo k id) :
    (contract (GF := GF) cpu b s lo k).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,exec,out⟩ := path (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.FrameAllocator.Probe.Existing
