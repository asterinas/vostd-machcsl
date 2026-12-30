import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Client
import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Proof

/-! Link the already verified atomic operation to the disjoint
code windows on either side of the DFS back edge. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open Start (Depth Slice)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t u v : State} {a z : PAddr}
    {d i : Nat} {x : BitVec 32} {r : Slice} {l : Depth}
open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a d r i l x) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      (s.own cpu) rows exitPC (t.own cpu) ∧ Post b s t a d r i l x := by
  have access := Tree.access cpu hc b rsw
  have invoke := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (callRun s)
  obtain ⟨t,locked,out⟩ := Table.Lock.runSlot (s := called s) (rsw := rsw)
    cpu hc image p cov ram h.frame h.ptr h.lock h.clear
  have back : jumpPc ((called s).regs.get 1) = resumePC := by
    change jumpPc resumePC = _
    decide +kernel
  rw [back] at locked
  have recur := (route h out).path cpu hc image access
  exact ⟨_,(invoke.append locked).append recur,post p h out⟩

theorem valid (h : Ready b s a d r i l x) :
    (contract (GF := GF) cpu b s a d r i l x).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,proof⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact proof

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
