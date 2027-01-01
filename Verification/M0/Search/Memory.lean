import Verification.M0.Search.Comparisons
import M0.Certificates.Generation.FindMemory
import M0.Certificates.Family.Queries.FindNext.Memory.Link

/-! Propose reusable code paths for /memory. The file supplies the
matched node, the inherited widths and the first RAM tuple offset. -/
namespace M0.FileChecks.Structural
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)

local instance memoryWindow : Stack.Window := .whole
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

structure Ram where
  library : Library
  path : Memory.Path
  code : path.checked = true

def Ram.accepts (s : Ram) (dt : File) :=
  Memory.accepts s.library s.path image dt s.path.span.params .opaque

private theorem memorySite : Fdt.Format.Library.Site Memory.site image :=
  ⟨by decide,by decide,by decide,by decide,fun _ => maskCheck⟩

theorem Ram.trace (s : Ram) {dt : File}
    (decoded : (Runtime.discover dt).isSome = true) (ok : s.accepts dt = true) :
    ∃ n, Family.discover image dt n = true := by
  obtain ⟨rs,read⟩ := Option.isSome_iff_exists.mp decoded
  exact Memory.accepted memorySite s.code read ok

elab "memory_path% " src:ident ", " j:num : term => do
  match Memory.propose image (← embedded src) j.getNat with
  | .error msg => throwError "{msg}"
  | .ok path => return toExpr path

elab "derive_memory " src:ident " as " name:ident : command => do
  let (j,calls) ← visits src "memory"
  let pos := Syntax.mkNumLit (toString j)
  let path := suffix name "Path"
  let code := suffix name "Code"
  let paths ← comparisonsAt src name `memory (some j) calls
  elabCommand (← `(def $path : Memory.Path := memory_path% $src, $pos))
  elabCommand (← `(theorem $code : Memory.Path.checked $path = true := by kernel_rfl))
  elabCommand (← `(def $name : Ram := ⟨$paths,$path,$code⟩))

def memory? (src : Ident) := find src ``Ram ``Ram.accepts

def lookupMemory (src steps proof : Ident) (candidate : Name) : CommandElabM Unit := do
  let verified := mkCIdent candidate
  let run := suffix proof "Exists"
  logInfo m!"Checking the /memory lookup structurally with {candidate}"
  elabCommand (← `(theorem $run : ∃ n, Family.discover image $src n = true :=
    Ram.trace $verified (by kernel_rfl) (by kernel_rfl)))
  elabCommand (← `(noncomputable def $steps : Nat := Classical.choose $run))
  elabCommand (← `(theorem $proof : Family.discover image $src $steps = true :=
    Classical.choose_spec $run))

end M0.FileChecks.Structural
