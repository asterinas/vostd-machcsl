import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Proof
import M0.Runtime.Kspace.Table.DirectMap.Release.Scan.Spec

/-! Link the release prologue to the first descending PTE test.
Its bounds are the original slice's half-open interval. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t : State} {a : PAddr} {d : Nat} {r : Slice}

open Iris.BI Iris.ProofMode

theorem Post.args (h : Post b s t a d r) : Scan.Args t a r.stop r.first :=
  ⟨h.stop,h.first,h.bound,h.ptr⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a d r) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC (s.own cpu)
      head startPC (t.own cpu) ∧ Post b s t a d r := by
  have beginPath := inspectPath (rsw := rsw) cpu hc image p cov ram h
  have finish := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw)
    _ _ _ _ _ (afterRun h)
  rw [←rowsEq]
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

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
