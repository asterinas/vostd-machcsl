import Verification.M0.GuardedQueries

/-! Check one target without naming a template, a proof or a list of
permitted layouts. Guarded ancillary queries can be reused independently
when the complete file and traversal caches miss. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

private def ordinary (src name : Ident) : CommandElabM Unit :=
  do elabCommand (← `(open scoped BoundedISA BoundedSearch in
    verify_input $src using_observed [] as $name))

/-- Do not execute the selected ISA probe for an empty target. A
successful resource decode with zero IDs means neither launch condition
can hold. This is a rejection by the planner, with no claim about how
the kernel would behave if started in violation of those conditions.
Editable source profiles still check a representative when required. -/
elab "verify_input " src:ident " as " name:ident : command => do
  let tree ← liftTermElabM (embedded src)
  let some resources := Runtime.discover tree
    | throwError "Could not decode the target DTB resources"
  if resources.ids.isEmpty then
    logInfo "The resource decoder found no selectable hart. Checking the negative launch result."
    return ← emitCachedInput src name (← `(BootFile.of_no_harts (by kernel_rfl)))
  if let some proof ← Archive.find src tree then
    return ← Archive.emit proof src name
  -- Keep the efficient built-in ISA proof whenever it applies.
  if Feature.Canonical.accepts image tree (Feature.Canonical.offsets tree) then
    return ← ordinary src name
  let lib := mkIdent (name.getId.appendAfter "Library")
  elabCommand (← `(private def $lib : Traversal.Library := traversal_library%))
  let target := mkConst (← resolveGlobalConstNoOverload src)
  let candidate := mkApp4 (mkConst ``Traversal.Library.derive)
    (mkConst (← resolveGlobalConstNoOverload lib)) (mkConst ``image) target
    (mkApp (mkConst ``FromFile.harts) target)
  if ← Archive.reduces candidate ``Option.some then
    logInfo "The imported instruction proofs cover the target traversal"
    elabCommand (← `(open scoped BoundedISA BoundedSearch in
      verify_input $src using_traversal $lib as $name))
  else
    ordinary src name

end M0.FileChecks
