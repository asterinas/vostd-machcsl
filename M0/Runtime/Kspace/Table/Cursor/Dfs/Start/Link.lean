import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Proof

/-! Apply the nonleaf prologue to either the caller's selected
subtree or a child reached through a recursive callback. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open Pool.Transfer
open PadIntegral (Read core move literal branch)
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat}
    {m : Memory} {l : BitVec 8}
variable {r : Slice}


open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a d r) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows exitPC (u.own cpu) ∧ Post b s u a d r := by
  have beginPath := inspectPath (rsw := rsw) cpu hc image p cov ram h
  have finish := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw)
    _ _ _ _ _ (afterRun h)
  rw [Early.code,List.map_append] at finish
  exact ⟨_,beginPath.append finish,post h p⟩

theorem valid (h : Ready b s a d r) :
    (contract (GF := GF) cpu b s a d r).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,proof⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact proof

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
