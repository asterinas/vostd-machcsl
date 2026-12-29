import M0.Runtime.FrameAllocator.PushChunk.More.Proof
import M0.Runtime.FrameAllocator.PushChunk.More.Support
import M0.Runtime.FrameAllocator.PushFront.More.Link

/-! Reuse the known list identity and push ahead of an existing head. -/
namespace M0.Runtime.FrameAllocator.PushChunk.More
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s : State} {lo prev id len total tail : PAddr} {k : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem path (h : Ready b s lo k prev id len total tail) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry (s.own cpu)
      rows Insert.returnPC (t.own cpu) ∧ Post b s t lo k prev id len total tail := by
  obtain ⟨u,enter,one⟩ := start (rsw := rsw) cpu hc bank p cov ram h.insert
    h.published h.frame h.cell
  obtain ⟨v,visit,two⟩ := Probe.Existing.path (rsw := rsw) cpu hc bank p cov ram (probe p h one)
  obtain ⟨t,push,last⟩ := PushFront.More.path (rsw := rsw) cpu hc bank p cov ram (pushReady p h one two)
  exact ⟨_,Replay.Program.embedTransition ((enter.append visit).append push) (support b lo k),
    ⟨_,_,one,two,last⟩⟩

theorem valid (h : Ready b s lo k prev id len total tail) :
    (contract (GF := GF) cpu b s lo k prev id len total tail).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,exec,out⟩ := path (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.FrameAllocator.PushChunk.More
