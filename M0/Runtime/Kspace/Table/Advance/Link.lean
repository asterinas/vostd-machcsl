import M0.Runtime.Kspace.Table.Advance.Proof
import M0.Runtime.Kspace.Table.Unlock.Link

/-! Bridge a successful call to the next root entry or to the final
guard release. The failure path has its own endpoint. -/
namespace M0.Runtime.Kspace.Table.Advance
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {rsw : Nat → BitVec 2} {b : BootConfig}
    {s : State} {a sp child : PAddr} {i : Nat} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram)
include hc image

theorem reject (access : Mapped.Access cpu cfg K)
    (one : s.regs.get 19 = 1) (miss : s.regs.get 10 ≠ 1) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) failed failPC (t.own cpu) ∧ Failed s t := by
  obtain ⟨exec,post⟩ := missRun one miss
  exact ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ exec,post⟩

variable (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include p cov ram

theorem run (h : Ready b s a sp i child) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows (nextPC i) (t.own cpu) ∧ Post b s t a sp i child := by
  have access := Tree.access cpu hc b rsw
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (enterRun h)
  have middle := Unlock.runSlot (rsw := rsw) cpu hc image p cov ram (guardReady h)
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (backRun h)
  exact ⟨_,(first.append middle).append last,post p h⟩

theorem valid (h : Ready b s a sp i child) :
    (contract (GF := GF) cpu b s a sp i child).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Advance
