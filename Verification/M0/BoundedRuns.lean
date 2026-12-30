import Verification.M0.SelectedParts

/-! Repartition the proposals for each fresh traversal or property
query. Keep the checked skip_node calls and the ordinary postconditions.
The original proof commands still check every intermediate state. -/
namespace M0.FileChecks.BoundedSearch
open Lean Elab MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries
open M0.Early M0.Mapped Allocation Allocation.Processors
open M0.Artifact (image)

/-- Obtain the ordinary proposed length and subtree book. Keep the
actual proof of the book and the final state independent of the split. -/
private def propose [Stack.Window] (dt : File) {mask : Mask} {d : Data}
    (start : Cut) (stop : PAddr) (rule : Segments.Rule mask d) :
    Term.TermElabM Lean.Expr := do
  let group ← proposeSkipCuts dt (← TraversalCache.knownSkips) mask d start stop rule
  let .app (.app pair original) book := group | throwError "Expected cuts and a subtree book"
  let n ← MachCSL.Tactic.closedNat (mkApp (mkConst ``Feature.length) original)
  if n ≤ BoundedISA.cutLimit then return group
  match proposeParts rule start n BoundedISA.cutLimit with
  | .ok cuts =>
    logInfo m!"Checking {n} blocks in {cuts.length} bounded steps"
    return mkApp2 pair (toExpr cuts) book
  | .error msg => throwError "{msg}"

elab "bounded_search% " src:ident ", " path:ident : term => do
  let dt ← embedded src
  match path.getId.eraseMacroScopes with
  | `memory =>
    letI : Stack.Window := .deep
    propose dt (Cut.freeze KA.fdtMemory Discover.start) Geometry.DecodeStart.pc
      (Segments.names dt (Discover.data image dt))
  | `processors =>
    propose dt (Cut.freeze KA.cpus Enter.initial) Buffer.startPC
      (Segments.names dt (Enter.data dt (roBytes image)))
  | `arguments =>
    letI : Stack.Window := .whole
    propose dt (Reloc.Args.start dt) M0.Args.returnPC
      (Segments.subtrees Pattern.Sweep.argumentSites dt (Reloc.Args.data image dt))
  | `reservations =>
    letI : Stack.Window := .deep
    propose dt (Reserve.start dt) Geometry.CollectStart.pc
      (Segments.subtrees Pattern.Sweep.deep dt (Discover.data image dt))
  | `initramfs =>
    letI : Stack.Window := .deep
    propose dt Reserve.initStart Geometry.CollectEnd.pc
      (Segments.subtrees Pattern.Sweep.deep dt (Reserve.initData image dt))
  | `extensions =>
    propose dt Feature.start Feature.stop
      (Segments.names dt (Feature.data image dt) (mask := probeMask dt))
  | _ => throwError "Unknown DTB query"

elab "bounded_child% " src:ident ", " index:num ", " parent:num ", " pos:num : term => do
  let dt ← embedded src
  let f := Child.counting (index.getNat == 0)
  let step : Child.Step := ⟨parent.getNat,pos.getNat,0,0,0⟩
  propose dt (Cut.freeze KA.fdtChild (Child.start f step dt)) f.ret
    (Segments.names dt (raw dt (roBytes image) (Child.writable f)))

scoped macro_rules
  | `(observed_cuts% $src:ident, $path:ident) => `(bounded_search% $src, $path)
  | `(memory_cuts% $src:ident) => `(bounded_search% $src, memory)
  | `(enter_cuts% $src:ident) => `(bounded_search% $src, processors)
  | `(iterator_cuts% $src:ident, $i:num, $p:num, $x:num) =>
    `(bounded_child% $src, $i, $p, $x)

end M0.FileChecks.BoundedSearch
