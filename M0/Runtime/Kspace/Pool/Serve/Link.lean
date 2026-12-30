import M0.Runtime.Kspace.Pool.Serve.Proof
import M0.Runtime.Kspace.Pool.Success.Link

/-! The exhausted return already reached the balancing function in
Choose. The success path still has to return from alloc_chunk. -/
namespace M0.Runtime.Kspace.Pool.Serve
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {m : Model} {s u : State} {r : RegMap} {req : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem run (h : Ready b m req s r u) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Choose.exitPC m req)
      (u.own cpu) Success.rows BalanceCall.exitPC (t.own cpu) ∧ Post b m req s r t := by
  by_cases hit : granted m req
  · obtain ⟨t,path,done⟩ := Success.run (rsw := rsw) cpu hc bank p cov ram (h.hit hit)
    unfold granted at hit
    rw [Choose.exitPC,ite_eq_left hit]
    exact ⟨t,path,success h hit done⟩
  unfold granted at hit
  rw [Choose.exitPC,ite_eq_right hit]
  exact ⟨u,Replay.Program.embedTransition (Binary.done cpu _ _ _) (List.nil_subset _),empty h hit⟩

theorem valid (h : Ready b m req s r u) :
    (contract (GF := GF) cpu b m req s r u).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Serve
