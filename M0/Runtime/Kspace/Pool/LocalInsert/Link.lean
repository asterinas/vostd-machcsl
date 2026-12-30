import M0.Runtime.Kspace.Pool.LocalInsert.Proof

/-! Instantiate the dynamic descriptor accesses in the live tree.
The caller supplies a detached block and the two disjoint pools. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early M0.Bare M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s : State} {base sp lo : PAddr} {k : Nat} {g l : Model}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem run (h : Ready b s base sp lo k g l) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu) rows
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b s t base sp lo k g l :=
  runAt cpu hc bank p cov (Tree.access cpu hc b rsw) (Slot.dynamic cpu hc p cov ram) h

theorem valid (h : Ready b s base sp lo k g l) :
    (contract (GF := GF) cpu b s base sp lo k g l).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.LocalInsert
