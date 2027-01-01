import M0.Certificates.Generation.FindReserve
import M0.DeviceTree.Format.Reservations
import Verification.M0.Search.Comparisons
import Verification.M0.Observed
import M0.Certificates.Generation.FindInitrd
import M0.Certificates.Family.Queries.FindNext.Initrd.Read

/-! Reuse the checked instruction contracts for all three query stages.
The generator sees a sample tree. The resulting library contains no
tree, selected cursor offsets, subtree traces or prescribed node order.
New inputs are checked against the structure and the observed loads. -/
namespace M0.FileChecks.Structural
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)
local instance searchWindow : Stack.Window := .whole
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

structure Search where
  args : Library
  initrd : Library
  opening : Opening
  path : Success.MatchPath
  start : opening.checked = true
  code : path.checked Success.arguments Success.initrd = true

/-- Firmware may leave arbitrary bytes between aligned tokens. The wire
format checker still validates every boundary and all observed loads. -/
def Search.accepts (s : Search) (dt : File) :=
  Fdt.Format.Library.success s.args s.initrd s.opening Success.arguments Success.initrd
    image dt s.path s.path.params .opaque

private theorem first : Fdt.Format.Library.Site Success.arguments image :=
  ⟨by decide,by decide,by decide,by decide,fun _ => maskCheck⟩

private theorem second : Fdt.Format.Library.Site Success.initrd image :=
  ⟨by decide,by decide,by decide,by decide,first.ro⟩

/-- The count is an output of the masked execution proof. Keeping it
existential avoids computing a second run just to measure the trace. -/
theorem Search.trace (s : Search) {dt : File}
    (decoded : (Runtime.discover dt).isSome = true) (ok : s.accepts dt = true) :
    ∃ n, argumentRun dt n := by
  obtain ⟨rs,read⟩ := Option.isSome_iff_exists.mp decoded
  exact Fdt.Format.Library.success_trace first second s.start s.code read ok

private def root (dt : File) :=
  FindNext.proposeOpening image dt Success.arguments (min 512 (Fdt.word dt 36))

elab "search_opening% " src:ident : term => do
  match root (← embedded src) with
  | .error msg => throwError "{msg}"
  | .ok x => return toExpr x

elab "search_match% " src:ident ", " j:num : term => do
  let dt ← embedded src
  let .ok x := root dt | throwError "Missing the first child path"
  match Success.proposeMatch image dt Success.arguments Success.initrd x j.getNat with
  | .error msg => throwError "{msg}"
  | .ok path => return toExpr path

/-- Propose only the matched paths and independent comparison shapes.
No execution of a skipped node is needed to build this library. -/
elab "derive_chosen " src:ident " as " name:ident : command => do
  let (j,calls) ← visits src
  let pos := Syntax.mkNumLit (toString j)
  let opening := suffix name "Opening"
  let start := suffix name "Start"
  let path := suffix name "Match"
  let code := suffix name "Code"
  elabCommand (← `(def $opening : Opening := search_opening% $src))
  elabCommand (← `(theorem $start : Opening.checked $opening = true := by kernel_rfl))
  let left ← comparisons src name `arguments calls
  let right ← comparisons src name `initrd calls
  elabCommand (← `(def $path : Success.MatchPath := search_match% $src, $pos))
  elabCommand (← `(theorem $code :
    Success.MatchPath.checked $path Success.arguments Success.initrd = true := by kernel_rfl))
  elabCommand (← `(def $name : Search := ⟨$left,$right,$opening,$path,$start,$code⟩))

structure Collection where
  library : Library
  body : Initrd.Path
  code : body.checked = true

def Collection.accepts (s : Collection) (dt : File) :=
  Initrd.accepts s.library s.body image dt s.body.span.params .opaque

private theorem third : Fdt.Format.Library.Site Initrd.site image :=
  ⟨by decide,by decide,by decide,by decide,first.ro⟩

theorem Collection.trace (s : Collection) {dt : File}
    (decoded : (Runtime.discover dt).isSome = true) (ok : s.accepts dt = true) :
    ∃ n, initrdRun dt n := by
  obtain ⟨rs,read⟩ := Option.isSome_iff_exists.mp decoded
  exact Initrd.accepted third s.code read ok

elab "search_collection% " src:ident ", " j:num : term => do
  match Initrd.propose image (← embedded src) j.getNat with
  | .error msg => throwError "{msg}"
  | .ok piece => return toExpr piece

/-- The separate initrd lookup starts with a different stack, after the
two reservation queries. Its prefix reuses the same structural induction. -/
elab "derive_initrd " src:ident " as " name:ident : command => do
  let (j,calls) ← visits src
  let pos := Syntax.mkNumLit (toString j)
  let path := suffix name "Path"
  let code := suffix name "Code"
  let paths ← comparisons src name `collection calls
  elabCommand (← `(def $path : Initrd.Path := search_collection% $src, $pos))
  elabCommand (← `(theorem $code : Initrd.Path.checked $path = true := by kernel_rfl))
  elabCommand (← `(def $name : Collection := ⟨$paths,$path,$code⟩))

structure Tables where
  direct : Library
  aliases : Library
  path : Reservations.Path
  code : path.checked = true

def Tables.accepts (s : Tables) (dt : File) :=
  Fdt.Format.Library.reservations s.direct s.aliases image dt s.path .opaque

private theorem directSite : Fdt.Format.Library.Site Reservations.direct image :=
  ⟨by decide,by decide,by decide,by decide,first.ro⟩

private theorem aliasSite : Fdt.Format.Library.Site Reservations.aliases image :=
  ⟨by decide,by decide,by decide,by decide,first.ro⟩

theorem Tables.trace (s : Tables) {dt : File}
    (decoded : (Runtime.discover dt).isSome = true) (ok : s.accepts dt = true) :
    ∃ n, reserveRun dt n := by
  obtain ⟨rs,read⟩ := Option.isSome_iff_exists.mp decoded
  exact Fdt.Format.Library.reservations_trace directSite aliasSite s.code read ok

elab "search_reservations% " src:ident : term => do
  match Reservations.propose image (← embedded src) with
  | .error msg => throwError "{msg}"
  | .ok path => return toExpr path

/-- If both components are absent, the reader tries every immediate
child twice. The two comparisons have independent keys and output slots. -/
elab "derive_reservations " src:ident " as " name:ident : command => do
  let dt ← liftTermElabM (embedded src)
  let some doc := Fdt.Format.decode dt .opaque | throwError "Unsupported DTB structure"
  let direct := Fdt.Format.Library.report doc "reserved-memory"
  let aliases := Fdt.Format.Library.report doc "aliases"
  let .missing := direct.outcome | throwError "Expected an absent /reserved-memory"
  let .missing := aliases.outcome | throwError "Expected an absent /aliases"
  let path := suffix name "Path"
  let code := suffix name "Code"
  let left ← comparisons src name `direct direct.calls
  let right ← comparisons src name `aliases aliases.calls
  elabCommand (← `(def $path : Reservations.Path := search_reservations% $src))
  elabCommand (← `(theorem $code : Reservations.Path.checked $path = true := by kernel_rfl))
  elabCommand (← `(def $name : Tables := ⟨$left,$right,$path,$code⟩))

private def applySearch (src result : Ident) (kind check valid predicate : Name)
    (message : String) : CommandElabM Bool := do
  let some k ← find src kind check | return false
  let trace := mkCIdent valid
  let post := mkCIdent predicate
  let candidate := mkCIdent k
  let run := suffix result "Exists"
  logInfo m!"Checking {message} structurally with {k}"
  elabCommand (← `(theorem $run : ∃ n, $post $src n :=
    $trace $candidate (by kernel_rfl) (by kernel_rfl)))
  elabCommand (← `(theorem $result : $post $src (Classical.choose $run) :=
    Classical.choose_spec $run))
  return true

def check (src result : Ident) :=
  applySearch src result ``Search ``Search.accepts ``Search.trace ``argumentRun
    "both /chosen searches"

def checkCollection (src result : Ident) :=
  applySearch src result ``Collection ``Collection.accepts ``Collection.trace ``initrdRun
    "the standalone initrd search"

def checkTables (src result : Ident) :=
  applySearch src result ``Tables ``Tables.accepts ``Tables.trace ``reserveRun
    "the reservation lookup and its alias retry"

end M0.FileChecks.Structural
