import M0.Runtime.Kspace.Table.DirectMap.Release.Proof
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Link
import M0.Runtime.Kspace.Table.DirectMap.Release.Scan.Link
import M0.Runtime.Kspace.Table.DirectMap.Release.Finish.Link

/-! Compose the live descriptor load, all leaf loads, release fence,
byte store and stack return under the same translation resource. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open Cursor.Dfs.Start (Slice)

variable {b : BootConfig} {s t u v : State} {a : PAddr} {d : Nat} {r : Slice} {f : Bytes}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a d r f) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      iprop(s.own cpu ∗ block a 4096 f) rows (jumpPc (s.regs.get 1))
      iprop(t.own cpu ∗ block a 4096 f) ∧ Post b s t a d r := by
  obtain ⟨u,path,out⟩ := Enter.run (rsw := rsw) cpu hc image p cov ram h.toReady
  obtain ⟨pos,hi⟩ := Cursor.Dfs.Start.Slice.indices h.valid
  obtain ⟨v,steps,scan⟩ := Scan.runRange cpu hc (Tree.access cpu hc b rsw) ram
    h.region out.args pos hi h.leaves
  obtain ⟨t,back,done⟩ := Finish.run (rsw := rsw) cpu hc image p cov ram (h.finish p out scan)
  exact ⟨t,((path.frame _).append steps).append (back.frame _),⟨u,v,out,scan,done⟩⟩

theorem valid (h : Ready b s a d r f) :
    (contract (GF := GF) cpu b s a d r f).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Release
