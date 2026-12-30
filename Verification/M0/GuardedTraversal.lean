import M0.Certificates.Family.Traversal.Fields.Spec
import Verification.M0.Traversal

/-! Register a traversal for use with varying payloads. The ordinary
proposal supplies only candidate block counts and cursor offsets. Every
search and child step must actually run under the stronger guard. -/
namespace M0.FileChecks
open Lean Elab Command M0.Runtime.Reloc Family
open M0.Artifact (image)

/-- By default protect every CPU's ISA and the structure suffix after
the two resource nodes. Imports discover the declaration by its type. -/
syntax "check_guarded_traversal " ident (" hiding " term)? " as " ident : command

elab_rules : command
| `(check_guarded_traversal $src $[hiding $fields]? as $name) => do
  let slots ← if let some xs := fields then pure xs else `(Traversal.Fields.suggested $src)
  let blocks ← liftTermElabM do
    let count ← Term.elabTermEnsuringType (← `((List.map Prod.fst (memory_cuts% $src).1).sum))
      (some (mkConst ``Nat))
    MachCSL.Tactic.closedNat (← instantiateMVars count)
  let n := Syntax.mkNumLit (toString blocks)
  let route := mkIdent (name.getId.appendAfter "Route")
  elabCommand (← `(private def $route : Child.Route := traversal_route% $src))
  elabCommand (← `(def $name : Traversal.Fields.Cache image $src $slots :=
    ⟨$n,$route,by as_aux_lemma => kernel_rfl,by as_aux_lemma => kernel_rfl,
      by as_aux_lemma => kernel_rfl⟩))

end M0.FileChecks
