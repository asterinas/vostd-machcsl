import Verification.M0.Search.Comparisons
import M0.Certificates.Generation.FindCpus
import M0.Certificates.Family.Queries.FindNext.Cpus.Link

/-! Produce a reusable /cpus contract. The target determines the
first-property and child cursors, checked by the actual CPU reader. -/
namespace M0.FileChecks.Structural
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

structure Processor where
  library : Library
  path : Cpus.Path
  code : path.checked = true

def Processor.accepts (s : Processor) (dt : File) :=
  (Queries.cursors dt).isSome &&
    Cpus.accepts s.library s.path image dt (Queries.parent dt) (Queries.firstChild dt)
      s.path.span.params .opaque

private theorem processorSite : Fdt.Format.Library.Site Cpus.site image :=
  ⟨by decide,by decide,by decide,by decide,fun _ => maskCheck⟩

theorem Processor.trace (s : Processor) {dt : File}
    (decoded : (Runtime.discover dt).isSome = true) (ok : s.accepts dt = true) :
    ∃ n, ∀ xs, Family.enter image dt ⟨n,⟨Queries.parent dt,Queries.firstChild dt,xs⟩⟩ = true := by
  obtain ⟨rs,read⟩ := Option.isSome_iff_exists.mp decoded
  exact Cpus.accepted processorSite s.code read (Bool.and_eq_true_iff.mp ok).2

elab "processor_path% " src:ident ", " j:num : term => do
  match Cpus.propose image (← embedded src) j.getNat with
  | .error msg => throwError "{msg}"
  | .ok path => return toExpr path

elab "derive_cpus " src:ident " as " name:ident : command => do
  let (j,calls) ← visits src "cpus"
  let pos := Syntax.mkNumLit (toString j)
  let path := suffix name "Path"
  let code := suffix name "Code"
  let paths ← comparisons src name `cpus calls
  elabCommand (← `(def $path : Cpus.Path := processor_path% $src, $pos))
  elabCommand (← `(theorem $code : Cpus.Path.checked $path = true := by kernel_rfl))
  elabCommand (← `(def $name : Processor := ⟨$paths,$path,$code⟩))

def processor? (src : Ident) := find src ``Processor ``Processor.accepts

/-- Only the proof's block count is selected by choice. All iterator
steps, cursor offsets and return values are still explicit data. -/
def entry (src route proof : Ident) (candidate : Name) (children : Term) : CommandElabM Unit := do
  let verified := mkCIdent candidate
  let run := suffix proof "Exists"
  logInfo m!"Checking the /cpus lookup structurally with {candidate}"
  elabCommand (← `(theorem $run :
    ∃ n, ∀ xs, Family.enter image $src ⟨n,⟨Queries.parent $src,Queries.firstChild $src,xs⟩⟩ = true :=
      Processor.trace $verified (by kernel_rfl) (by kernel_rfl)))
  elabCommand (← `(noncomputable def $route : Child.Route :=
    ⟨Classical.choose $run,$children⟩))
  elabCommand (← `(theorem $proof : Family.enter image $src $route = true :=
    Classical.choose_spec $run (Child.Route.children $route).items))

end M0.FileChecks.Structural
