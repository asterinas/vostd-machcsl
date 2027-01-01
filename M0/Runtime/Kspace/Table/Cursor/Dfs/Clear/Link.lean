import M0.Runtime.Kspace.Table.Cursor.Dfs.Clear.Proof
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Link

/-! One call rule from a held descriptor at any of the four levels.
The leaf return needs no heap access. All other levels borrow the
page to scan exactly the supplied interval. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Clear
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat} {l : BitVec 8}

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a d l) (region : Memset.Region b.ram a 4096) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Start.entry
      iprop(s.own cpu ∗ block a 4096 (fun _ => 0)) rows (Empty.exitPC s)
      iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) ∧ Post s t d := by
  rcases h.range with rfl | ⟨r,rfl,base,lo,hi,valid⟩
  · obtain ⟨t,path,out⟩ := leaf (rsw := rsw) cpu hc image p cov ram h.input
    exact ⟨t,Replay.Program.embedTransition (path.frame _) subset,out⟩
  have ready : Start.Ready b s a d r := ⟨h.input,base,lo,hi,valid⟩
  obtain ⟨u,start,push⟩ := Start.run (rsw := rsw) cpu hc image p cov ram ready
  obtain ⟨v,loop,done⟩ := Empty.run cpu hc image (Tree.access cpu hc b rsw) ram ready push region
  exact ⟨v,(start.frame _).append loop,Restored.empty ready push done,
    by rw [done.mem]; exact push.writes⟩

theorem valid (h : Ready b s a d l) (region : Memset.Region b.ram a 4096) :
    (contract (GF := GF) cpu s a d).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc image p cov ram h region
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.Cursor.Dfs.Clear
