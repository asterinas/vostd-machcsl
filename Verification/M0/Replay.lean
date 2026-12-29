import Verification.M0.Inspection

/-! Allow the byte observations of a CPU subtree to miss the fast
pattern. Keep the file-derived block counts. Recover only the cuts
for the failed searches and check them against the masked interpreter. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private def scheduled [Stack.Window] (tree : File) (d : Data) (initial : Cut)
    (path : Search) : Term.TermElabM Lean.Expr := do
  let mut c := initial
  let mut states := #[]
  for n in schedule tree path do
    let some q := Family.advance (scanMask tree) d c n
      | throwError "masked search stopped at PC {c.pc} in a group of {n} blocks"
    states := states.push (n,q)
    c := q
  return toExpr states.toList

elab "schedule_cuts% " src:ident ", " which:ident : term => do
  let tree ← embedded src
  match which.getId.eraseMacroScopes with
  | `arguments =>
    letI : Stack.Window := .whole
    scheduled tree (Reloc.Args.data image tree) (Reloc.Args.start tree) .arguments
  | `reservations =>
    letI : Stack.Window := Stack.Window.deep
    scheduled tree (Discover.data image tree) (Reserve.start tree) .reservations
  | `initramfs =>
    letI : Stack.Window := Stack.Window.deep
    scheduled tree (Reserve.initData image tree) Reserve.initStart .initramfs
  | _ => throwError "unknown DTB query"

macro "verify_cuts " parts:ident " using " window:term : tactic =>
  `(tactic| (
    refine @Queries.reduce $window _ _ _ _ _ _ $parts ?_ ?_ ?_
    · kernel_rfl
    · kernel_rfl
    repeat' refine @Family.push $window _ _ _ _ _ _ _ (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

/-- Replay a search in bounded groups. The proposed intermediate states
do not occur in the exported statement. -/
elab "check_query " src:ident ", " path:ident " as " result:ident : command => do
  let parts := mkIdent (result.getId.appendAfter "Cuts")
  let query := mkIdent (`M0.Runtime.Reloc.Family.Queries ++ path.getId.eraseMacroScopes)
  elabCommand (← `(private def $parts : List (Nat × Cut) := schedule_cuts% $src, $path))
  -- Giving the kernel a closed instance keeps each auxiliary equality
  -- closed even for the lower stack used in the reservation searches.
  let frame ← if path.getId.eraseMacroScopes == `arguments then
    `(Stack.Window.whole) else `(Stack.Window.deep)
  elabCommand (← `(theorem $result : $query image $src = true := by
    unfold $query
    verify_cuts $parts using $frame))

end M0.FileChecks
