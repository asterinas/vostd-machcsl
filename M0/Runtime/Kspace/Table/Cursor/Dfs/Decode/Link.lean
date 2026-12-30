import M0.Runtime.Kspace.Table.Cursor.Dfs.Decode.Proof

/-! Access the live descriptor using the metadata mapping. The table
page is no longer lent when the DFS checks its parent's level. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s : State} {parent child : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s parent child) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t child := by
  obtain ⟨l,word,inner⟩ := h.inner
  have access := Tree.access cpu hc b rsw
  have read := AllocEntry.loadLevel (rsw := rsw) cpu hc p cov ram h.frame
    entry levelRow 21 11 h.node word
  have check := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (testRun s inner)
  have prepare := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (bodyRun h l)
  exact ⟨_,(read.append check).append prepare,post s child l⟩

theorem valid (h : Ready b s parent child) :
    (contract (GF := GF) cpu s child).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
