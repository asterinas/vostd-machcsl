import M0.Runtime.Reloc.Family.Rounds

/-! Induction over CPU slots. A decision reads only the five status
bytes of the current slot. Neither the number of CPUs nor the earlier
status choices are indices of the local branch proofs. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

variable {img : Image} {src dt : File} {pos : Nat} {c t : Cut}

theorem focus (a : Agreement (scanMask src) src dt) (header : 40 ≤ pos) {b : Bool}
    (selected : hit src dt pos b = true) :
    Agreement (branchMask src pos) (paint src pos b) dt := by
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at selected
  refine ⟨by rw [paint,Edit.size,a.size],?_,?_⟩
  · intro j hj
    rw [paint,Edit.outside _ _ _ _ _ (.inl (by omega)),a.header j hj]
  intro j hj out
  rw [paint,Edit.size] at hj
  by_cases hx : (⟨pos,5⟩ : Hole).outside j 1
  · have ok : (scanMask src).outside j 1 := by
      refine ⟨out.1,fun p hp => ?_⟩
      by_cases same : p = ⟨pos,5⟩
      · exact same.symm ▸ hx
      exact out.2 p (List.mem_filter.mpr ⟨hp,decide_eq_true same⟩)
    rw [paint,Edit.outside _ _ _ _ _ (by
      change j+1 ≤ pos ∨ pos + 5 ≤ j at hx
      omega),a.bytes j hj ok]
  change ¬(j+1 ≤ pos ∨ pos+5 ≤ j) at hx
  have eq := selected (j-pos) (by omega)
  rw [show pos+(j-pos) = j by omega] at eq
  exact eq.symm

theorem update_ok (a : Agreement (scanMask src) src dt) {seen : Bool}
    (ok : update img src c t seen = true) :
    Path (data img dt) (invariant c seen) (invariant t true) 4 := by
  unfold update at ok
  split at ok <;> try contradiction
  rename_i u first
  cases inc : Counter.nextCut img src u with
  | none => rw [inc] at ok; contradiction
  | some v =>
    rw [inc,Option.any_some] at ok
    intro e bank m st
    exact Path.trans (Path.trans (Path.ofAdvance ((a.features img).advance_ok first))
      (Counter.valid dt inc)) (project ok)

theorem Round.path (a : Agreement (scanMask src) src dt) (seen : Bool) {r : Round}
    (ok : r.valid img src c) (allowed : r.supports src dt = true) :
    Path (data img dt) (invariant c seen) (invariant r.out (seen || r.enabled src dt))
      (r.blocks src dt) := by
  obtain ⟨header,skip,probe,back⟩ := ok
  unfold Round.blocks
  cases selected : r.enabled src dt with
  | false =>
    have failed : hit src dt r.pos false = true := by
      simpa only [Round.supports,selected,Bool.false_or] using allowed
    simp only [Bool.or_false, Bool.false_eq_true, ite_false]
    intro e bank m st
    exact join (focus a header failed) seen skip
  | true =>
    simp only [Bool.or_true,ite_true]
    obtain ⟨q,run,last⟩ := part (framedCompatible (focus a header selected) img) probe
    have both := Bool.and_eq_true_iff.mp last
    have pass : update img src q r.resume seen = true := by
      cases seen
      · exact both.1
      · exact both.2
    intro e bank m st
    exact Path.trans (Path.trans (preserve run seen) (update_ok a pass)) (join a true back)

theorem iterate (a : Agreement (scanMask src) src dt) (rs : List Round)
    (seen : Bool) (valid : loop img src c rs)
    (allowed : rs.all (Round.supports src dt) = true)
    (active : (seen || rs.any (Round.enabled src dt)) = true) :
    ∃ t, Path (data img dt) (invariant c seen) t (rs.map (Round.blocks src dt)).sum ∧ Final t := by
  induction rs generalizing c seen with
  | nil =>
    simp only [List.any_nil,Bool.or_false] at active
    subst seen
    exact ⟨_,Path.weaken rfl rfl (fun _ h => h),valid⟩
  | cons r rs ih =>
    rw [loop] at valid
    rw [List.all_cons,Bool.and_eq_true] at allowed
    rw [List.any_cons,← Bool.or_assoc] at active
    obtain ⟨t,run,last⟩ := ih _ valid.2 allowed.2 active
    exact ⟨t,Path.trans (r.path a seen valid.1 allowed.1) run,last⟩

theorem Plan.verify {p : Plan} (valid : p.valid img src)
    (a : Agreement (scanMask src) src dt) (ok : p.supports src dt = true) :
    Verified img dt (p.blocks src dt) := by
  obtain ⟨allowed,enabled⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,run,last⟩ := part (a.features img) valid.1
  obtain ⟨t,tail,post⟩ := iterate a p.rounds false valid.2 allowed (by simpa using enabled)
  exact ⟨t,Path.trans (run.trans (project last)) tail,post⟩

end M0.Runtime.Reloc.Feature
