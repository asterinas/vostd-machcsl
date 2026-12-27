import M0.Runtime.Reloc.Family.Canonical
import M0.Runtime.Reloc.Family.ProposeLoop

/-! Use the same checked ISA plan in the status and launch proofs.
A full guarded trace is still admissible for a different status layout. -/
namespace M0.Runtime.Reloc.Feature
open MachCSL

theorem consRound {img : Image} {src : File} {c : Cut} {r : Round} {rs : List Round}
    (h : r.valid img src c) (t : loop img src r.out rs) :
    loop img src c (r::rs) := ⟨h,t⟩

macro "check_isa_parts" : tactic =>
  `(tactic| (
    repeat' first
      | refine Pattern.ISA.push (by as_aux_lemma => kernel_rfl) ?_
      | refine Pattern.ISA.Lead.push (by as_aux_lemma => kernel_rfl) ?_
      | refine Family.push (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

macro "check_isa_plan" : tactic =>
  `(tactic| (
    constructor
    · check_isa_parts
    repeat' refine consRound (by
      refine ⟨by decide +kernel,?_,?_,?_⟩
      all_goals check_isa_parts) ?_
    rw [loop]
    decide +kernel))

inductive Evidence where
  | derived
  | shared (plan : Plan)
  | trace (parts : Pieces)
  deriving Lean.ToExpr

def Evidence.count (src : File) : Evidence → Nat
  | .derived => Canonical.blocks src src (Canonical.offsets src)
  | .shared p => p.blocks src src
  | .trace parts => length parts

def Evidence.Valid (img : Image) (src : File) : Evidence → Prop
  | .derived => Canonical.accepts img src (Canonical.offsets src) = true ∧
      (Canonical.layout src).stable src = true
  | .shared p => p.valid img src ∧ p.stable src = true
  | .trace parts => Family.checked (Family.probeMask src) (data img src) Final start parts

theorem Evidence.sound {img : Image} {src : File} {e : Evidence} (ok : e.Valid img src) :
    Family.FeatureProof img src (e.count src) := by
  cases e with
  | derived =>
    rw [Evidence.Valid] at ok
    rw [Evidence.count,Canonical.blocks_eq]
    exact Plan.evidence (Canonical.sound ok.1) ok.2
  | shared p =>
    rw [Evidence.Valid] at ok
    exact Plan.evidence ok.1 ok.2
  | trace parts =>
    exact Family.FeatureProof.ofTrace ⟨parts,rfl,ok⟩

def proposeEvidence (img : Image) (dt : File) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let ids := Canonical.offsets dt
  if Canonical.accepts img dt ids && (Canonical.plan dt ids).stable dt then
    Lean.logInfo m!"ISA proof from {ids.length} status offsets, no saved branch traces"
    return Lean.toExpr Evidence.derived
  if let .ok p := proposePlan img dt then
    if p.stable dt then
      Lean.logInfo m!"proposed ISA loop over {p.rounds.length} CPU slots"
      return Lean.toExpr (Evidence.shared p)
  let raw ← proposeCuts (Family.probeMask dt) (data img dt) start stop
  return Lean.mkApp (Lean.mkConst ``Evidence.trace) raw

end M0.Runtime.Reloc.Feature
