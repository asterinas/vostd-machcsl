import Verification.M0.Search.Comparisons
import M0.Certificates.Generation.FindExtensions
import M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Link

/-! Reuse the structural /cpus search from the ISA caller. The proposed
boundary starts an independent proof of the selected extension probes.
The theorem checks its registers and every proposed stack cell. -/
namespace M0.FileChecks.Structural
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

structure Extensions where
  library : Library
  path : Cpus.ISA.Path
  code : path.checked = true

def Extensions.target (s : Extensions) (dt : File) : Cut :=
  (Cpus.ISA.output s.path.span s.path.matched.final dt).getD Feature.start

def Extensions.accepts (s : Extensions) (dt : File) :=
  Cpus.ISA.accepts s.library s.path image dt (s.target dt) s.path.span.params .opaque

private theorem extensionSite : Fdt.Format.Library.Site Cpus.ISA.site image :=
  ⟨by decide,by decide,by decide,by decide,fun _ => maskCheck⟩

theorem Extensions.trace (s : Extensions) {dt : File}
    (decoded : (Runtime.discover dt).isSome = true) (ok : s.accepts dt = true) :
    ∃ n, Cpus.ISA.Prefix image dt (s.target dt) n := by
  obtain ⟨rs,read⟩ := Option.isSome_iff_exists.mp decoded
  exact Cpus.ISA.accepted extensionSite s.code read ok

/-- A hint for the proposal generator. An incorrect hint cannot establish
the continuation, which is checked against the actual returned cut. -/
private structure Hint where
  name : Name
  span : Success.Span
  result : Pattern.ISA.Snapshot

private initialize hints : SimplePersistentEnvExtension Hint (Array Hint) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun groups => groups.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

private def propose (src : Ident) (j : Nat) : TermElabM Cpus.ISA.Path := do
  match Cpus.ISA.propose image (← embedded src) j with
  | .error msg => throwError "{msg}"
  | .ok path => return path

elab "extension_path% " src:ident ", " j:num : term => do
  return toExpr (← propose src j.getNat)

elab "derive_extension_search " src:ident " as " name:ident : command => do
  let (j,calls) ← visits src "cpus"
  let pos := Syntax.mkNumLit (toString j)
  let path := suffix name "Path"
  let code := suffix name "Code"
  let paths ← comparisons src name `extensions calls
  elabCommand (← `(def $path : Cpus.ISA.Path := extension_path% $src, $pos))
  elabCommand (← `(theorem $code : Cpus.ISA.Path.checked $path = true := by kernel_rfl))
  elabCommand (← `(def $name : Extensions := ⟨$paths,$path,$code⟩))
  let candidate ← resolveGlobalConstNoOverload name
  let shape ← liftTermElabM (propose src j)
  modifyEnv (hints.addEntry · ⟨candidate,shape.span,shape.matched.final⟩)

def proposedReturn (dt : File) (name : Name) : TermElabM Cut := do
  let some entry := (hints.getState (← getEnv)).find? (·.name == name)
    | throwError "Missing ISA return proposal for {name}"
  let some target := Cpus.ISA.output entry.span entry.result dt
    | throwError "Missing /cpus component"
  return target

def extensions? (src : Ident) : CommandElabM (Option Name) := do
  let candidates := hints.getState (← getEnv)
  if candidates.isEmpty then return none
  let some name ← find src ``Extensions ``Extensions.accepts | return none
  return if candidates.any (·.name == name) then some name else none

end M0.FileChecks.Structural
