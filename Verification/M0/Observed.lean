import Verification.M0.Traversal

/-! Recover traversal lengths from execution when even the file-derived
schedule fails. The search bound limits only the proposal. All proposed
cuts must pass the masked interpreter and the ordinary return checks. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def argumentRun (dt : File) (n : Nat) :=
  @Family.Trace Stack.Window.whole (scanMask dt) (Reloc.Args.data image dt) Reloc.Args.Final (Reloc.Args.start dt) n

def reserveRun (dt : File) (n : Nat) :=
  @Family.Trace Stack.Window.deep (scanMask dt) (Discover.data image dt)
    (fun c => Reserve.empty c = true) (Reserve.start dt) n

def initrdRun (dt : File) (n : Nat) :=
  @Family.Trace Stack.Window.deep (scanMask dt) (Reserve.initData image dt)
    (fun c => Reserve.noInitrd c = true) Reserve.initStart n

def extensionRun (dt : File) (n : Nat) :=
  Family.Trace (probeMask dt) (Feature.data image dt) Feature.Final Feature.start n

elab "observed_cuts% " src:ident ", " path:ident : term => do
  let dt ← embedded src
  match path.getId.eraseMacroScopes with
  | `arguments =>
    letI : Stack.Window := .whole
    proposeSkipCuts dt (← TraversalCache.knownSkips) _ _ (Reloc.Args.start dt) M0.Args.returnPC
      (Queries.Segments.subtrees Pattern.Sweep.argumentSites dt (Reloc.Args.data image dt))
  | `reservations =>
    letI : Stack.Window := Stack.Window.deep
    proposeSkipCuts dt (← TraversalCache.knownSkips) _ _ (Reserve.start dt) Geometry.CollectStart.pc
      (Queries.Segments.subtrees Pattern.Sweep.deep dt (Discover.data image dt))
  | `initramfs =>
    letI : Stack.Window := Stack.Window.deep
    proposeSkipCuts dt (← TraversalCache.knownSkips) _ _ Reserve.initStart Geometry.CollectEnd.pc
      (Queries.Segments.subtrees Pattern.Sweep.deep dt (Reserve.initData image dt))
  | `extensions =>
    proposeSkipCuts dt (← TraversalCache.knownSkips) _ _ Feature.start Feature.stop
      (Queries.Segments.names dt (Feature.data image dt) (mask := probeMask dt))
  | _ => throwError "unknown traversal"

/-- Both scheduled and dynamically sized cuts use the same verified
segment rule. The extension probe has a different status mask. -/
def traversalStep (src path : Ident) (parts : Option Ident := none) :
    CommandElabM (Term × Term) := do
  let assemble (post frame mask data fixed rule : Term) : CommandElabM (Term × Term) := do
    let code ← parts.mapM (fun name => do
      checkPieces name frame (← `(observed_cuts% $src, $path)))
    pure (post,← checkedStep src frame mask data fixed rule code)
  let search (post frame pick data fixed : Term) : CommandElabM (Term × Term) := do
    let rule ← `(@Queries.Segments.subtrees $frame $pick $src $data rfl rfl)
    assemble post frame (← `(scanMask $src)) data fixed rule
  match path.getId.eraseMacroScopes with
    | `arguments =>
      search (← `(argumentRun)) (← `(Stack.Window.whole))
        (← `(Pattern.Sweep.argumentSites)) (← `(Reloc.Args.data image $src))
        (← `(Queries.arguments_independent image $src))
    | `reservations =>
      search (← `(reserveRun)) (← `(Stack.Window.deep))
        (← `(Pattern.Sweep.deep)) (← `(Discover.data image $src))
        (← `(Queries.discover_independent image $src))
    | `initramfs =>
      search (← `(initrdRun)) (← `(Stack.Window.deep))
        (← `(Pattern.Sweep.deep)) (← `(Reserve.initData image $src))
        (← `(Queries.arguments_independent image $src))
    | `extensions =>
      let data ← `(Feature.data image $src)
      let mask ← `(probeMask $src)
      assemble (← `(extensionRun)) (← `(Stack.Window.initial)) mask data
        (← `(Queries.feature_independent image $src))
        (← `(@Queries.Segments.names Stack.Window.initial $src $data rfl rfl $mask))
    | _ => throwError "unknown traversal"

elab "check_run " src:ident ", " path:ident " as " name:ident : command => do
  let parts := mkIdent (name.getId.appendAfter "Cuts")
  let steps := mkIdent (name.getId.appendAfter "Blocks")
  let (post,tacticStep) ← traversalStep src path parts
  elabCommand (← `(def $steps : Nat := (List.map Prod.fst $parts).sum))
  elabCommand (← `(theorem $name : $post $src $steps := by
    prove_traversal $parts using $tacticStep))

end M0.FileChecks
