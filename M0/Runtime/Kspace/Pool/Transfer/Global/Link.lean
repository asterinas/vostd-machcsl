import M0.Runtime.Kspace.Pool.Transfer.Global.Proof

/-! From a call to alloc_chunk to the jump through the original ra,
for the same tree token in every branch. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

theorem size : rows.length = 218 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {m : Model} {s : State} {d req : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem run (h : Ready b m d req s) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.globalAllocChunk
      (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b m d req s t := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,route,scan⟩ := h.runSelect
  have start := route.path cpu hc bank access
  by_cases hit : Serve.granted m req
  · obtain ⟨t,last,post⟩ := hitPath (rsw := rsw) cpu hc bank p cov ram h hit scan
    rw [rows,List.append_assoc]
    exact ⟨t,start.append last,post⟩
  obtain ⟨t,ret,post⟩ := miss h p hit scan
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ ret
  rw [rows,List.append_assoc]
  exact ⟨t,start.append (Replay.Program.embedTransition last
    (fun _ hi => List.mem_append_right _ (popSubset false hi))),post⟩

theorem valid (h : Ready b m d req s) :
    (contract (GF := GF) cpu b m d req s).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Transfer.Global
