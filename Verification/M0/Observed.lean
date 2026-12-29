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
    proposeCuts (scanMask dt) (Reloc.Args.data image dt) (Reloc.Args.start dt) M0.Args.returnPC
  | `reservations =>
    letI : Stack.Window := Stack.Window.deep
    proposeCuts (scanMask dt) (Discover.data image dt) (Reserve.start dt) Geometry.CollectStart.pc
  | `initramfs =>
    letI : Stack.Window := Stack.Window.deep
    proposeCuts (scanMask dt) (Reserve.initData image dt) Reserve.initStart Geometry.CollectEnd.pc
  | `extensions =>
    proposeCuts (probeMask dt) (Feature.data image dt) Feature.start Feature.stop
  | _ => throwError "unknown traversal"

elab "check_run " src:ident ", " path:ident " as " name:ident : command => do
  let parts := mkIdent (name.getId.appendAfter "Cuts")
  let steps := mkIdent (name.getId.appendAfter "Blocks")
  let (post,window) ← match path.getId.eraseMacroScopes with
    | `arguments => pure (← `(argumentRun),← `(Stack.Window.whole))
    | `reservations => pure (← `(reserveRun),← `(Stack.Window.deep))
    | `initramfs => pure (← `(initrdRun),← `(Stack.Window.deep))
    | `extensions => pure (← `(extensionRun),← `(Stack.Window.initial))
    | _ => throwError "unknown traversal"
  elabCommand (← `(private def $parts : List (Nat × Cut) := observed_cuts% $src, $path))
  elabCommand (← `(def $steps : Nat := (List.map Prod.fst $parts).sum))
  elabCommand (← `(theorem $name : $post $src $steps := by
    prove_traversal $parts using $window))

end M0.FileChecks
