import M0.Runtime.FrameAllocator.Lists.Proof

/-! A single insert_chunk contract covers both empty and occupied
lists when the peer is absent from the target order. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open M0.Mapped Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s : State} {lo : PAddr} {k : Nat} {model : Model}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem path (h : Ready b s lo k model) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry (s.own cpu)
      PushChunk.More.rows Insert.returnPC (t.own cpu) ∧ Post b s t lo k model := by
  cases head : model.heads k with
  | nil =>
    obtain ⟨t,run,out⟩ := PushChunk.path (rsw := rsw) cpu hc bank p cov ram (h.vacant head)
    exact ⟨t,Replay.Program.embedTransition run
      (fun _ hit => List.mem_append_left PushChunk.More.extra hit),
      h.afterInsert p head out⟩
  | cons a xs =>
    obtain ⟨t,run,out⟩ := PushChunk.More.path (rsw := rsw) cpu hc bank p cov ram (h.occupied head)
    exact ⟨t,run,h.afterMore p head out⟩

theorem valid (h : Ready b s lo k model) :
    (contract (GF := GF) cpu b s lo k model).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,run,post⟩ := path (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply run.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Lists
