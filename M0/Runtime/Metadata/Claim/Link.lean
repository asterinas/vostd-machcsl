import M0.Runtime.Metadata.Claim.Proof

namespace M0.Runtime.Metadata.Claim
open MachCSL M0.Early M0.Mapped Allocation Iris Iris.BI Iris.ProofMode

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {k : Kind} {s : State} {va pa : PAddr} {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Access cpu cfg K) (dyn : Dynamic cpu cfg K va pa) (h : Ready k s va pa) :
    (contract (GF := GF) cpu k s pa).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence (machine cpu hc access dyn h) .rfl
  iintro H
  iexists State.mk ((s.regs.set (old k) (-1)).set (result k) 0) (put pa 8 0 s.mem)
  iframe H
  ipureintro
  exact ⟨rfl,rfl⟩

end M0.Runtime.Metadata.Claim
