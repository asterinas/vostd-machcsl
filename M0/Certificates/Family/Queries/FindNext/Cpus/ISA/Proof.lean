import M0.Certificates.Family.ProbeProof
import M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Spec

/-! Transport the successful lookup to arbitrary compatible CPU data
and compose it with a separately verified extension scan. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped Success

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

variable {img : Image} {src dt : File} {n k j : Nat} {s : Path}
  {p : Pattern.Params} {target : Cut} {masks : Feature.Masks}

private theorem policy (img : Image) (dt : File) :
    Policy site img dt (data img dt) 0x3ee8 true := by
  refine ⟨?_,rfl,fun _ h => h,discover_independent img dt⟩
  unfold Scope
  decide +kernel

private theorem independent (img : Image) (dt : File) : Independent (Feature.data img dt) := by
  intro r a op x h
  change Feature.featureExtra dt a op = some x at h
  by_cases e : op = .lb
  · subst op
    rw [Feature.featureExtra] at h
    split at h
    · cases h; rfl
    cases h
  have same : Feature.featureExtra dt a op = Enter.extra dt a op := by
    cases op <;> first | rfl | contradiction
  exact discover_independent img dt r a op x (same.symm.trans h)

/-- The search never needs the logging byte readable by the continuation. -/
private theorem narrow {e : Env} {bank : RamBank} {m : Memory}
    (a : Access e (Feature.data img dt) bank m) : Access e (data img dt) bank m := by
  refine ⟨?_,a.inside,a.text,a.ro⟩
  intro st addr op x hit
  cases op <;> try exact a.extra st addr _ x hit
  cases hit

theorem trace {body fields : Nat} (before : Success.Origin site img src (scanMask src)
    (Opening.limit src) body fields j) (code : s.checked = true)
    (ok : s.accepts img src p body fields j target = true) : ∃ n, Prefix img src target n := by
  obtain ⟨entry,same⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨observed,_⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨n,q,r,run,pc,gp,ext⟩ := s.toCall.execute (start:=Feature.start) (policy img src)
    (space img src) before (by unfold Separate; decide +kernel) (by kernel_rfl) code observed
  rw [Pattern.ISA.same_eq same]
  refine ⟨n,fun {dt} fixed => ⟨bind r saved,?_,gp⟩⟩
  have agrees : Compatible (scanMask src) (data img src) (data img dt) :=
    ⟨fixed.size,rfl,rfl,fixed.enter_eq,fixed.octet⟩
  intro e bank m st acc mem
  obtain ⟨u,replay,stack,allowed⟩ := Feature.Path.ofAdvance (agrees.advance_ok run) (narrow acc) mem
  refine ⟨u,?_,?_,allowed⟩
  · simp only [pc,Model.state,ext.regs] at replay
    rw [Substitution.cut,Cut.thaw,Pattern.ISA.Snapshot.cut,Cut.thaw]
    exact replay
  intro x hx
  apply stack x
  apply ext.sub
  rw [Substitution.cut,Pattern.ISA.Snapshot.cut,Cut.thaw] at hx
  exact hx

/-- Resume a proof after a structurally verified call. The free
registers of the continuation are instantiated with its actual results. -/
theorem Segment.follow {h : Mask} {c : Cut} (left : Segment img src h c target n)
    (agree : Agreement h src dt)
    (right : ∃ t, Feature.Path (Feature.data img dt) target t k ∧ Feature.FinalFor masks t) :
    ∃ t, Feature.Path (Feature.data img dt) c t (n+k) ∧ Feature.FinalFor masks t := by
  obtain ⟨r,head,gp⟩ := left agree
  obtain ⟨t,body,post⟩ := right
  exact ⟨_,head.trans (Substitution.path r (independent img dt r) body),
    Substitution.result r gp post⟩

/-- Any extension loop proof from the returned cut can be used after
the search. Its exact low and high masks survive substitution. -/
theorem Prefix.join (left : Prefix img src target n)
    (right : ∀ {dt}, Agreement (probeMask src) src dt →
      ∃ t, Feature.Path (Feature.data img dt) target t k ∧ Feature.FinalFor masks t) :
    FeatureProof img src (n+k) masks := by
  intro dt agree
  exact Segment.follow left agree.toScan (right agree)

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
