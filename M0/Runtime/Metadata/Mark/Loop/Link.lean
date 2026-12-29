import M0.Runtime.Metadata.Mark.Loop.Proof
import M0.Runtime.Metadata.Mark.Complete

/-! Complete the caller's sweep, construct the descriptor segment
itself and restore the saved context of ostd::init. -/
namespace M0.Runtime.Metadata.Mark.Loop
open MachCSL M0.Early M0.Mapped Allocation Borrow Pools M0.Regions.Normalize
open FrameMeta (metaSP)
open Cursors (afterMetadata)
open Iris

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {c : Cursors} {done : List Kind} {i n : Nat}
    {r : FreeRAM} {s t u : State} {first : Bool}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (h : Ready b c s) :
    (contract (GF := GF) cpu b c s).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,execution,post⟩ := path (rsw := rsw) cpu hc bank p cov ram supply pages h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence execution .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

structure Complete (b : BootConfig) (c : Cursors) (s t : State) : Prop where
  trace : ∃ u, Post b c (finished b) 0 s u ∧ MetadataPage.Complete b c (finished b) u t

theorem complete (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (h : Ready b c s) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Start.loopPC
      (s.own cpu) fullRows ReturnMeta.exitPC (t.own cpu) ∧ Complete b c s t := by
  obtain ⟨u,body,post⟩ := path (rsw := rsw) cpu hc bank p cov ram supply pages h
  have new : Kind.descriptors ∉ finished b := by unfold finished; split <;> decide
  obtain ⟨t,ret,last⟩ := MetadataPage.complete (rsw := rsw) cpu hc bank p cov ram supply pages
    post.stock new post.sp
  exact ⟨t,body.append ret,⟨u,post,last⟩⟩

end M0.Runtime.Metadata.Mark.Loop
