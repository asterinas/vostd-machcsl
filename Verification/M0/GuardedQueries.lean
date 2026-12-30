import M0.Certificates.Family.Queries.Retarget
import Verification.M0.Archive

/-! Cache each independent FDT query with an optional stronger guard.
Unmatched calls retain the ordinary checked traversal. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

private def queryKind (path : Ident) : Option (Name × Name) :=
  match path.getId.eraseMacroScopes with
  | `arguments => some (``Queries.Search.arguments,``argumentRun)
  | `reservations => some (``Queries.Search.reservations,``reserveRun)
  | `initramfs => some (``Queries.Search.initramfs,``initrdRun)
  | _ => none

/-- Generate cuts with the ordinary bounded proposal. Prove them under
the extended guard, including each shared skip_node instruction body. -/
elab "check_guarded_query " src:ident ", " path:ident " hiding " fields:term " as " name:ident :
    command => do
  let some (k,_) := queryKind path | throwError "Unknown ancillary DTB query"
  let kind := mkCIdent k
  let parts := mkIdent (name.getId.appendAfter "Cuts")
  let frame ← if k == ``Queries.Search.arguments then
    `(Stack.Window.whole) else `(Stack.Window.deep)
  let data ← match path.getId.eraseMacroScopes with
    | `arguments => `(Reloc.Args.data image $src)
    | `reservations => `(Discover.data image $src)
    | _ => `(Reserve.initData image $src)
  let fixed ← if k == ``Queries.Search.reservations then
    `(Queries.discover_independent image $src) else `(Queries.arguments_independent image $src)
  let code ← checkPieces parts frame (← `(bounded_search% $src, $path))
  let mask ← `(Traversal.Fields.mask $src $fields)
  let rule ← `(@Queries.Segments.names $frame $src $data rfl rfl $mask)
  let step ← checkedStep src frame mask data fixed rule code
  elabCommand (← `(def $name : Queries.Saved image $src $kind $fields :=
    ⟨(List.map Prod.fst $parts).sum,by prove_traversal $parts using $step⟩))

namespace Archive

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
