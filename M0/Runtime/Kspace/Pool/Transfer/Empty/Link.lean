import M0.Runtime.Kspace.Pool.Transfer.Empty.Proof
import M0.Runtime.Kspace.Pool.Transfer.Caller.Link

/-! Instantiate the two recursive calls with the actual count loads
and failure return. No local insertion is reachable on this branch.
The closed contract depends only on the stack and the global counts. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Empty
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {dst : PAddr}
    {d k : Nat} (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc bank access

theorem callbacks (m : Memory) (dst : PAddr) :
    Caller.Callbacks (GF := GF) ⟨cpu,cfg,K,rows⟩ (model m dst) := by
  refine ⟨fun _ hi => List.mem_append_left _ hi,?_,?_⟩
  · intro x y k out d s step small lo hi al live space stack src req
    obtain ⟨pos,rfl⟩ := step
    obtain ⟨t,run,post⟩ := proof m dst pos small lo hi al live space stack src req
    exact ⟨t,Replay.Program.embedTransition (run.path cpu hc bank access)
      (fun _ hit => List.mem_append_right _ hit),post⟩
  intro _ _ _ _ _ _ impossible
  exact False.elim impossible

theorem run (h : Ready s dst d k) :
    ∃ t, Binary.path phys K cpu cfg Transfer.entry (s.own cpu)
      rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post s t d := by
  have calls := callbacks cpu hc bank access s.mem dst
  have ready : Caller.Ready (model s.mem dst) () d k s :=
    ⟨h.toArgs,h.small,h.room,h.space,h.counts,.refl _ _ _⟩
  obtain ⟨t,path,post⟩ := Caller.run ⟨hc,bank,access,calls⟩ ready (eval _ _ _ h.positive)
  exact ⟨t,path,post.regs,post.effect,post.holds.2⟩

theorem valid (h : Ready s dst d k) : (contract cpu s d).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Transfer.Empty
