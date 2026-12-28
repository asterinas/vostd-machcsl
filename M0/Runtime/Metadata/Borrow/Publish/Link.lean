import M0.Runtime.Metadata.Borrow.Publish.Proof

/-! The same machine-code proof works with a marked page-table path
or any other mapping resource that supplies the requisite access. -/
namespace M0.Runtime.Metadata.Borrow.Publish
open MachCSL M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {s : State} {pa : PAddr} {l : Layout}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready s pa l) :
    (contract (GF := GF) cpu s pa l).Valid phys K cpu cfg := by
  obtain ⟨t,exec,post⟩ := run h
  have path := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Metadata.Borrow.Publish
