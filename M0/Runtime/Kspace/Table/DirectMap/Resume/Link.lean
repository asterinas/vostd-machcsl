import M0.Runtime.Kspace.Table.DirectMap.Resume.Proof
import M0.Runtime.Program

/-! Keep the union of both instruction windows in the code requirement,
while a request below the new level skips the leaf jump. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Resume
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 2300000
open Iris Iris.BI Iris.ProofMode
variable {s t : State} {base child request : PAddr} {step : Step}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s base child request step) (l : Layout base step) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC step request) (t.own cpu) ∧
      Post s t base child step := by
  obtain ⟨old,prev⟩ := h.stale
  have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h l prev)
  refine ⟨_,?_,post h l old⟩
  rw [rows,sites,Early.code,List.map_append,exitPC]
  by_cases leafAt : request = step.next
  · rw [ite_eq_left leafAt] at path ⊢
    exact path.append (Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (jumpRun _))
  rw [ite_eq_right leafAt] at path ⊢
  exact Replay.Program.embedTransition path fun _ hx => List.mem_append_left _ hx

theorem valid (h : Ready s base child request step) (l : Layout base step) :
    (contract (GF := GF) cpu s base child request step).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h l
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Resume
