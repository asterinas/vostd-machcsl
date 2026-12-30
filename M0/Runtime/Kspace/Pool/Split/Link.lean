import M0.Runtime.Kspace.Pool.Split.Proof
import M0.Runtime.Kspace.Pool.Divide.Link
import M0.Runtime.Kspace.Pool.Split.Finish

/-! The mapped contract retains the translation resources and
hands the reduced left descriptor to the success epilogue. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s : State} {a sp : PAddr} {req k : Nat} {model : Model}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem run (h : Ready b s a sp req k model) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows exitPC (t.own cpu) ∧ Post b s t a sp req k model := by
  obtain ⟨t,exec,post⟩ := Divide.run (rsw := rsw) .shared cpu hc bank p cov ram h.atGlobal
  exact ⟨t,exec,Post.ofGlobal post⟩

theorem valid (h : Ready b s a sp req k model) :
    (contract (GF := GF) cpu b s a sp req k model).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Split
