import M0.Runtime.Kspace.Table.DirectMap.Branch.Proof

/-! The same chosen level determines the checked PTE and
which function receives the machine state after its valid-bit test. -/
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

theorem run (limit : PAddr) (h : Ready s sp cursor item) :
    ∃ t, Binary.path phys K cpu cfg (Check.exitPC limit) (s.own cpu) rows (target limit) (t.own cpu) ∧
      Post s t limit sp cursor item := by
  unfold Check.exitPC target
  by_cases wide : Cursor.wide limit = true
  · simp only [ite_eq_left wide]
    have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (reportRun s)
    refine ⟨_,Replay.Program.embedTransition path (List.subset_append_right ..),rfl,h.stack,h.table,?_,?_,?_,?_⟩
    all_goals rw [ite_eq_left wide]; rfl
  simp only [ite_eq_right wide]
  have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (replaceRun h)
  refine ⟨_,Replay.Program.embedTransition path (List.subset_append_left ..),rfl,h.stack,h.table,?_,?_,?_,?_⟩
  all_goals rw [ite_eq_right wide]; rfl

theorem valid (limit : PAddr) (h : Ready s sp cursor item) :
    (contract (GF := GF) cpu s limit sp cursor item).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access limit h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Branch
