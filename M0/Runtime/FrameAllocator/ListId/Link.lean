import M0.Runtime.FrameAllocator.ListId.Proof

/-! Both sites use the same counter. The caller supplies its current
value and evidence that the exhaustion branch is not taken. -/
namespace M0.Runtime.FrameAllocator.ListId
open MachCSL M0.Early M0.Mapped Allocation Metadata
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    {s : State} {id : PAddr}

include hc bank access

theorem path (q : Phase) (word : Word s.mem counter 8 id) (safe : id.toNat < 2^63-1) :
    ∃ t, Binary.path phys K cpu cfg (entry q) (s.own cpu) (rows q) (exitPC q) (t.own cpu) ∧
      Post s t id := by
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (setupRun q s)
  have step := increment cpu hc access q (s := prepared q s) rfl rfl word
  have checked := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun q s safe)
  exact ⟨_,(start.append step).append checked,postOf q word⟩

theorem valid (q : Phase) (word : Word s.mem counter 8 id) (safe : id.toNat < 2^63-1) :
    (contract cpu q s id).Valid phys K cpu cfg := by
  obtain ⟨t,run,post⟩ := path cpu hc bank access q word safe
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply run.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.ListId
