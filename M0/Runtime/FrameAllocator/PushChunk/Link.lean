import M0.Runtime.FrameAllocator.PushChunk.Proof
import M0.Runtime.FrameAllocator.PushChunk.Support
import M0.Runtime.FrameAllocator.PushFront.Link

/-! Link the first insertion or any later insertion into a distinct,
uninitialized order. Both probe branches return to the same caller. -/
namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s : State} {lo id total : PAddr} {k : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem path (h : Ready b s lo k id total) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry (s.own cpu)
      rows Insert.returnPC (t.own cpu) ∧ Post b s t lo k id total := by
  obtain ⟨u,enter,one⟩ := start (rsw := rsw) cpu hc bank p cov ram h.insert
    h.published h.frame h.cell
  obtain ⟨v,probe,two⟩ := Probe.path (rsw := rsw) cpu hc bank p cov ram (one.probe p h)
  obtain ⟨t,push,last⟩ := PushFront.pathAt cpu hc bank (Tree.access cpu hc b rsw)
    (Slot.dynamic cpu hc p cov ram h.frame) (PushFront.layout p h.frame h.insert.small)
    (pushReady p h one two) h.nonzero h.safe
  exact ⟨_,Replay.Program.embedTransition ((enter.append probe).append push) (support b lo k),
    ⟨_,_,one,two,last⟩⟩

theorem valid (h : Ready b s lo k id total) :
    (contract (GF := GF) cpu b s lo k id total).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,exec,out⟩ := path (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.FrameAllocator.PushChunk
