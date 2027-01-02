import Verification.M0.Search.Saved
import Verification.M0.Archive

/-! Cache each independent FDT query with an optional stronger guard.
Unmatched calls retain the ordinary checked traversal. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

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

end M0.FileChecks
