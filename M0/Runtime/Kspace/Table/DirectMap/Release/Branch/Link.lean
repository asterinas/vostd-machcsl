import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Proof

/-! Return the page unchanged before reading the metadata byte.
The recursive call has the same translation and caller stack. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

theorem included : rows ⊆ Release.rows ++ extra := by
  intro row hit
  rcases List.mem_append.mp hit with first | rest
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ first)))
  exact List.mem_append_right _ rest

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a child r i f) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg startPC
       iprop(s.own cpu ∗ block a 4096 f) rows entryPC
       iprop(t.own cpu ∗ block a 4096 f) ∧ Post s t child r i := by
  have access := Tree.access cpu hc b rsw
  have load := Table.Enter.lendPath cpu hc access ram (readRun h)
  have level := AllocEntry.loadLevel (rsw := rsw) (s := examined s child) cpu hc p cov ram
    h.frame levelPC levelRow 8 11 h.node h.level
  have check := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (testRun (examined s child) r)
  have lo := lowerRoute (s := (observed (examined s child) r).set 12 1) h.low h.current
  have hi := upperRoute (s := lower ((observed (examined s child) r).set 12 1) r i)
    h.high h.following
  have clamp := (lo.append hi).path cpu hc image access
  have send := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (callRun (s := prepared s child r i) rfl h.fits h.bias h.mask h.current)
  have recur := ((level.append check).append clamp).append send
  exact ⟨_,load.append (recur.frame _),post s child r i⟩

theorem valid (h : Ready b s a child r i f) :
    (contract (GF := GF) cpu s a child r i f).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,proof⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact proof

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
