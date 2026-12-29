import M0.Certificates.Family.Rounds

/-! Induction over CPU slots. A decision reads only the configured status
bytes of the current slot. Neither the number of CPUs nor the earlier
status choices are indices of the local branch proofs. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

variable {img : Image} {src dt : File} {pos : Nat} {c t : Cut}

theorem focus (a : Agreement (scanMask src) src dt) (header : 40 ≤ pos) {b : Bool}
    {width : StatusWidth} (selected : hit src dt pos b width = true) :
    Agreement (branchMask src pos width) (paint src pos b width) dt := by
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at selected
  refine ⟨by rw [paint,Edit.size,a.size],?_,?_⟩
  · intro j hj
    rw [paint,Edit.outside _ _ _ _ _ (.inl (by omega)),a.header j hj]
  intro j hj out
  rw [paint,Edit.size] at hj
  by_cases hx : (⟨pos,width.size⟩ : Hole).outside j 1
  · have ok : (scanMask src).outside j 1 := by
      refine ⟨out.1,fun p hp => ?_⟩
      by_cases same : p = ⟨pos,width.size⟩
      · exact same.symm ▸ hx
      exact out.2 p (List.mem_filter.mpr ⟨hp,decide_eq_true same⟩)
    rw [paint,Edit.outside _ _ _ _ _ (by
      change j+1 ≤ pos ∨ pos + width.size ≤ j at hx
      omega),a.bytes j hj ok]
  change ¬(j+1 ≤ pos ∨ pos+width.size ≤ j) at hx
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

/-- Keep the actual endpoint. Only an intermediate iteration projects
this state to the next common boundary. -/
theorem Round.executeVia (a : Agreement (scanMask src) src dt) (before after : Masks) {r : Round}
    {probeResult post : Cut → Prop} {n : Nat} {width : StatusWidth}
    (ok : r.checkVia img src c probeResult post width)
    (allowed : (hit src dt r.pos true width || hit src dt r.pos false width) = true)
    (finishProbe : ∀ t, probeResult t → Agreement (branchMask src r.pos width) (paint src r.pos true width) dt →
      Path (data img dt) (masked t before) (masked r.resume after) (n + 4)) :
    ∃ q, Path (data img dt) (masked c before) (masked q (if hit src dt r.pos true width then after else before))
      (if hit src dt r.pos true width then length r.probe + n + 4 + length r.back else length r.skip) ∧ post q := by
  obtain ⟨header,skip,probe,back⟩ := ok
  cases selected : hit src dt r.pos true width with
  | false =>
    have failed : hit src dt r.pos false width = true := by
      simpa only [selected,Bool.false_or] using allowed
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨q,run,last⟩ := part (framedCompatible (focus a header failed) img) skip
    exact ⟨q,preserveMasks run before,last⟩
  | true =>
    simp only [ite_true,Nat.add_assoc (length r.probe) n 4]
    have fixed := focus a header selected
    obtain ⟨u,run,result⟩ := part (framedCompatible fixed img) probe
    obtain ⟨t,ret,finish⟩ := part (framedCompatible a img) back
    exact ⟨t,Path.trans (Path.trans (preserveMasks run before) (finishProbe u result fixed))
      (preserveMasks ret after),finish⟩

theorem Round.execute (a : Agreement (scanMask src) src dt) (seen : Bool) {r : Round}
    {post : Cut → Prop} (ok : r.check img src c post) (allowed : r.supports src dt = true) :
    ∃ q, Path (data img dt) (invariant c seen) (invariant q (seen || r.enabled src dt))
      (r.blocks src dt) ∧ post q := by
  have branch : Masks.seen (seen || r.enabled src dt) =
      (if r.enabled src dt then .reference else Masks.seen seen) := by
    cases r.enabled src dt <;> simp [Masks.seen]
  simp only [invariant,branch]
  apply Round.executeVia (n := 0) (width := .usual) a (.seen seen) .reference ok allowed
  intro t result _
  obtain ⟨cold,warm⟩ := Bool.and_eq_true_iff.mp result
  cases seen
  · exact update_ok a (seen := false) cold
  · exact update_ok a (seen := true) warm

theorem Round.path (a : Agreement (scanMask src) src dt) (seen : Bool) {r : Round}
    (ok : r.valid img src c) (allowed : r.supports src dt = true) :
    Path (data img dt) (invariant c seen) (invariant r.out (seen || r.enabled src dt))
      (r.blocks src dt) := by
  obtain ⟨q,run,last⟩ := Round.execute a seen ok allowed
  exact Path.trans run (preserve (project last) _)

theorem iterate (a : Agreement (scanMask src) src dt) (rs : List Round)
    (seen : Bool) (valid : Loop img src c rs)
    (allowed : rs.all (Round.supports src dt) = true)
    (active : (seen || rs.any (Round.enabled src dt)) = true) :
    ∃ t, Path (data img dt) (invariant c seen) t (rs.map (Round.blocks src dt)).sum ∧ Final t := by
  induction valid generalizing seen with
  | done post =>
    simp only [List.any_nil,Bool.or_false] at active
    subst seen
    exact ⟨_,Path.weaken rfl rfl (fun _ h => h),post⟩
  | step head _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at allowed
    rw [List.any_cons,← Bool.or_assoc] at active
    obtain ⟨t,run,last⟩ := ih _ allowed.2 active
    exact ⟨t,Path.trans (Round.path a seen head allowed.1) run,last⟩
  | last head =>
    simp only [List.any_cons,List.any_nil,Bool.or_false] at active
    obtain ⟨t,run,last⟩ := Round.execute a seen head (Bool.and_eq_true_iff.mp allowed).1
    rw [active] at run
    exact ⟨_,run,last⟩

theorem Plan.verify {p : Plan} (valid : p.valid img src)
    (a : Agreement (scanMask src) src dt) (ok : p.supports src dt = true) :
    Verified img dt (p.blocks src dt) := by
  obtain ⟨allowed,enabled⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,run,last⟩ := part (a.features img) valid.1
  obtain ⟨t,tail,post⟩ := iterate a p.rounds false valid.2 allowed (by simpa using enabled)
  exact ⟨t,Path.trans (run.trans (project last)) tail,post⟩

end M0.Runtime.Reloc.Feature
