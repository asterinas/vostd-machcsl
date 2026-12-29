import M0.Runtime.Metadata.ResumeScan.Pending
import M0.Runtime.Metadata.Scan.Proof

/-! Returning after a right interval or skipping an empty right
interval consumes the current pool. Only the low-to-high transition
can restart the search. Reuse the initial split and selection proofs
without assuming either pool is nonempty. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL M0.Early Scan

set_option maxRecDepth 32768
set_option maxHeartbeats 1350000

variable {m : Model} {i : Item} {k : Pool} {s : State}

theorem after (h : Cursor m k s) (inputs : Inputs m s.mem) :
    ∃ t, Route (firstPool ++ search) freshPC s (endpoint m (m.afterPool k)) t ∧
      Progress s t ∧ Outcome m t (m.afterPool k) := by
  cases k with
  | high =>
    have run := checkRun h.toConstants h.offset
    rw [ite_eq_left (by decide)] at run
    have done : endpoint m (m.afterPool .high) = donePC := by
      change endPC m = _
      rw [endPC,ite_eq_left h.somePiece]
    rw [done]
    refine ⟨s,(Route.exactRun run).grow ?_,⟨.refl ..,rfl,rfl,rfl⟩,h.toConstants⟩
    intro x hx
    simp only [firstPool,List.mem_append]
    grind only
  | low =>
    have head : Header m .high s := ⟨h.toConstants,h.base,h.stop,h.offset,h.ptr⟩
    obtain ⟨t,split,edit,pair⟩ := difference head inputs
    obtain ⟨u,cont,step,result⟩ := searchHigh pair (inputs.keep edit.edit)
    have enter : endpoint m (m.afterPool .low) = Scan.endpoint (m.select .high) := by
      rw [Model.afterPool]
      cases eq : m.select .high <;> simp [endpoint,Scan.endpoint,endPC,eq]
    rw [enter]
    exact ⟨u,split.append cont,edit.trans step,result⟩

theorem advance (h : Dispatched m i s) (inputs : Inputs m s.mem) :
    ∃ t, Route sites (resumePC i) s (endpoint m (m.successor i)) t ∧
      Progress s t ∧ Outcome m t (m.successor i) := by
  rcases i with ⟨k,side⟩
  cases side with
  | right =>
    have succ : m.successor ⟨k,.right⟩ = m.afterPool k := by simp [Model.successor]
    rw [succ]
    obtain ⟨t,route,step,result⟩ := after h.toCursor inputs
    refine ⟨t,route.grow ?_,step,result⟩
    intro x hx
    simp only [sites,Scan.sites,List.mem_append] at hx ⊢
    grind only
  | left =>
    by_cases hit : (m.right k).nonempty = true
    · have succ : m.successor ⟨k,.left⟩ = some ⟨k,.right⟩ := by simp [Model.successor,hit]
      rw [succ]
      obtain ⟨t,route,step,result⟩ := found h inputs hit
      refine ⟨t,route.grow ?_,step,result⟩
      intro x hx
      have sub : retain ⊆ save := fun _ hi => List.mem_of_mem_drop hi
      have : x ∈ retain → x ∈ save := @sub x
      simp only [sites,Scan.sites,added,search,Scan.finish,List.mem_append] at hx ⊢
      grind only
    have succ : m.successor ⟨k,.left⟩ = m.afterPool k := by simp [Model.successor,hit]
    rw [succ]
    obtain ⟨skip,edit,cursor⟩ := missing h hit
    obtain ⟨t,route,step,result⟩ := after cursor (inputs.keep edit.edit)
    refine ⟨t,(skip.append route).grow ?_,edit.trans step,result⟩
    intro x hx
    simp only [sites,Scan.sites,added,List.mem_append] at hx ⊢
    grind only

theorem run (h : Ready m i s) :
    ∃ t, Route sites Scan.returnPC s (endpoint m (m.successor i)) t ∧ Post m i s t := by
  obtain ⟨u,head,step,cursor⟩ := resume h
  obtain ⟨t,rest,edit,result⟩ := advance cursor (h.inputs.keep step.edit)
  have done := step.trans edit
  refine ⟨t,(head.grow ?_).thenRun rest,done,h.inputs.keep done.edit,result⟩
  intro x hx
  simp only [sites,Scan.sites,added,List.mem_append] at hx ⊢
  grind only

end M0.Runtime.Metadata.ResumeScan
