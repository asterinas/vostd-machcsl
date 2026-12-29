import M0.Runtime.Metadata.Scan.Entry
import M0.Runtime.Metadata.Scan.Difference
import M0.Runtime.Metadata.Scan.Select
import M0.Runtime.Metadata.Scan.Emit

/-! The initial search checks both differences of the low range.
If neither is usable the same tests run over the high range, including
the case of an absent high pool. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL M0.Early Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {m : Model} {k : Pool} {i : Item} {s : State}

private theorem callSelected (h : Pair m k s) (inputs : Inputs m s.mem)
    (hit : m.select k = some i) :
    ∃ t, Route search testPC s Claim.fromUnused t ∧ Progress s t ∧ Called m i t := by
  obtain ⟨selectPath,selectedStep,choice⟩ := choose h hit
  obtain ⟨_,emitPath,emitStep,called⟩ := emit choice (inputs.keep selectedStep.edit)
  refine ⟨_,(selectPath.append emitPath).grow ?_,selectedStep.trans emitStep,called⟩
  intro x hx
  simp only [search,List.mem_append] at hx ⊢
  grind only

theorem searchHigh (h : Pair m .high s) (inputs : Inputs m s.mem) :
    ∃ t, Route search testPC s (endpoint (m.select .high)) t ∧
      Progress s t ∧ Outcome m t (m.select .high) := by
  cases eq : m.select .high with
  | some i => exact callSelected h inputs eq
  | none =>
    obtain ⟨t,route,step,constants⟩ := emptyRun h inputs
    have missed := skip h eq
    rw [ite_eq_left rfl] at missed
    refine ⟨t,(missed.append route).grow ?_,step,constants⟩
    intro x hx
    simp only [search,List.mem_append] at hx ⊢
    grind only

theorem searchLow (h : Pair m .low s) (inputs : Inputs m s.mem) :
    ∃ t, Route search testPC s (endpoint m.first) t ∧ Progress s t ∧ Outcome m t m.first := by
  unfold Model.first
  cases eq : m.select .low with
  | some i => exact callSelected h inputs eq
  | none =>
    obtain ⟨highPath,highStep,pair⟩ := retry h inputs
    obtain ⟨t,route,step,post⟩ := searchHigh pair (inputs.keep highStep.edit)
    have missed := skip h eq
    rw [ite_eq_right (by decide)] at missed
    refine ⟨t,((missed.append highPath).grow ?_).thenRun route,highStep.trans step,post⟩
    intro x hx
    simp only [search,List.mem_append] at hx ⊢
    grind only

theorem run (h : Ready m s) :
    ∃ t, Route sites entry s (endpoint m.first) t ∧ Post m s t := by
  obtain ⟨_,start,step,header⟩ := enter h
  obtain ⟨_,mid,edit,pair⟩ := difference header (h.toInputs.keep step.edit)
  obtain ⟨t,rest,last,post⟩ := searchLow pair (h.toInputs.keep (step.trans edit).edit)
  have done := (step.trans edit).trans last
  exact ⟨t,(start.append mid).append rest,done,h.toInputs.keep done.edit,post⟩

end M0.Runtime.Metadata.Scan
