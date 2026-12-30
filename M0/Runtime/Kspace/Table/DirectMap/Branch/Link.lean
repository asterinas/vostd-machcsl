import M0.Runtime.Kspace.Table.DirectMap.Branch.Proof

/-! The loaded valid bit selects the callee. Only the initial request
can infer this bit directly from the memory limit. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1700000

variable {s t : State} {limit sp cursor item : PAddr}

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runAt (present : Bool) (h : Ready s sp cursor item) :
    ∃ t, Binary.path phys K cpu cfg (if present then Check.presentPC else Check.vacantPC)
      (s.own cpu) rows (targetAt present) (t.own cpu) ∧ PostAt s t present sp cursor item := by
  cases present
  · have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (replaceRun h)
    exact ⟨_,Replay.Program.embedTransition path (List.subset_append_left ..),
      rfl,h.stack,h.table,rfl,rfl,rfl,rfl,rfl⟩
  have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (reportRun s)
  exact ⟨_,Replay.Program.embedTransition path (List.subset_append_right ..),
    rfl,h.stack,h.table,rfl,rfl,rfl,rfl,rfl⟩

theorem run (limit : PAddr) (h : Ready s sp cursor item) :
    ∃ t, Binary.path phys K cpu cfg (Check.exitPC limit) (s.own cpu) rows (target limit) (t.own cpu) ∧
      Post s t limit sp cursor item :=
  runAt cpu hc image access (Cursor.wide limit) h

theorem validAt (present : Bool) (h : Ready s sp cursor item) :
    (contractAt (GF := GF) cpu s present sp cursor item).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := runAt cpu hc image access present h
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem valid (limit : PAddr) (h : Ready s sp cursor item) :
    (contract (GF := GF) cpu s limit sp cursor item).Valid phys K cpu cfg :=
  validAt cpu hc image access (Cursor.wide limit) h

end M0.Runtime.Kspace.Table.DirectMap.Branch
