import M0.Certificates.Family.Queries.Retarget
import Verification.M0.Observed
import Verification.M0.Library
import M0.Safety.Launch

/-! Look up guarded query proofs before deriving a fresh structural path.
Every cache hit must still satisfy the target's byte agreement check. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

def queryKind (path : Ident) : Option (Name × Name) :=
  match path.getId.eraseMacroScopes with
  | `arguments => some (``Queries.Search.arguments,``argumentRun)
  | `reservations => some (``Queries.Search.reservations,``reserveRun)
  | `initramfs => some (``Queries.Search.initramfs,``initrdRun)
  | _ => none

namespace Archive

/-- Kernel reduction here is just a dispatch hint. On a miss the
ordinary proof generator remains available. The generated theorem
must check the same test without trusting this routine. -/
def reduces [Monad m] [MonadEnv m] (e : Lean.Expr) (ctor : Name) : m Bool := do
  let .ok v := Kernel.whnf (← getEnv) {} e | return false
  return v.isAppOf ctor

/-- Only closed, public, axiom-audited query proofs for the linked image
qualify. The generated theorem checks the target agreement again. -/
def findQuery (target : Ident) (kind : Name) : CommandElabM (Option Name) := do
  let tree := mkConst (← resolveGlobalConstNoOverload target)
  let allowed ← collectAxioms ``Runtime.fromCertifiedStub
  let mut choices := #[]
  for (name,c) in (← getEnv).constants do
    unless c.type.isAppOfArity ``Queries.Saved 4 do continue
    unless c.isDefinition && !name.isInternal && !isPrivateName name &&
        c.levelParams.isEmpty && !c.isUnsafe do continue
    let args := c.type.getAppArgs
    unless args[0]!.isConstOf ``image && args[2]!.isConstOf kind do continue
    let ok := mkApp3 (mkConst ``Traversal.Fields.accepts) args[1]! tree args[3]!
    if ← reduces ok ``Bool.true then
      if ← permitted allowed name then choices := choices.push name
  return (choices.qsort Name.quickLt)[0]?

end Archive

/-- All three calls return the same theorem type as the existing check_run
generator. ISA verification and placement remain independent. -/
elab_rules : command
  | `(check_run $src:ident, $path:ident as $name:ident) => do
    let some (kind,signature) := queryKind path | throwUnsupportedSyntax
    let some found ← Archive.findQuery src kind | throwUnsupportedSyntax
    let saved := mkCIdent found
    let post := mkCIdent signature
    logInfo m!"Reusing the checked {path.getId.eraseMacroScopes} query from {found}"
    elabCommand (← `(theorem $name : $post $src (Queries.Saved.blocks $saved) :=
      Queries.Saved.reuse (dt := $src) $saved (by kernel_rfl)))

end M0.FileChecks
