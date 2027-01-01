import Verification.M0.Library
import Verification.M0.Embedded
import M0.Certificates.Generation.FindNext
import M0.Certificates.Family.Queries.FindNext.Initrd.Spec
import M0.Certificates.Family.Queries.FindNext.Reservations.Close
import M0.Certificates.Family.Queries.FindNext.Memory.Spec
import M0.Certificates.Family.Queries.FindNext.Cpus.Spec
import M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Spec
import M0.DeviceTree.Format.Route
import M0.Safety.Launch

/-! Propose and check a library of comparison paths for a call site.
Each declaration uses the stack window of its own linked caller. -/
namespace M0.FileChecks.Structural
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem maskCheck : SkipReturn.MaskLiteral (Reloc.Args.data image ⟨0,[]⟩) := by
  unfold SkipReturn.MaskLiteral
  decide +kernel

def empty [Stack.Window] : Library := ⟨[],by simp⟩

def add [Stack.Window] (x : Template) (code : Ordinary.Prologue x) (lib : Library) : Library :=
  ⟨x :: lib.paths,by
    intro y h
    rcases List.mem_cons.mp h with rfl|old
    · exact code
    exact lib.verified _ old⟩

private def destination : Name → Option (Bool × SiteInfo)
  | `arguments => some (false,Success.arguments)
  | `initrd => some (false,Success.initrd)
  | `collection => some (false,Initrd.site)
  | `direct => some (false,Reservations.direct)
  | `aliases => some (false,Reservations.aliases)
  | `memory => some (false,Memory.site)
  | `cpus => some (true,Cpus.site)
  | `extensions => some (true,Cpus.ISA.site)
  | _ => none

elab "search_prologue% " src:ident ", " site:ident ", " j:num : term => do
  let dt ← embedded src
  let some (initial,a) := destination site.getId | throwError "Unknown comparison site {site}"
  letI : Stack.Window := if initial then .initial else .whole
  match FindNext.propose image dt a.stack a.cursor a.out a.key j.getNat (Opening.limit dt) with
  | .error msg => throwError "{msg}"
  | .ok shape => return toExpr shape

def suffix (name : Ident) (s : String) := mkIdent (name.getId.appendAfter s)

/-- An optional matching position can also supply the path up to the first
name byte. This lets a first-child sample handle later inserted siblings. -/
def comparisonsAt (src name : Ident) (site : Name) (matched : Option Nat)
    (visits : List Fdt.Format.Library.Visit) : CommandElabM Term := do
  let some (initial,_) := destination site | throwError "Unknown comparison site {site}"
  let window ← if initial then `(Stack.Window.initial) else `(Stack.Window.whole)
  let stage := mkIdent site
  let table ← `(@empty $window)
  let some j := (visits.head?.map (·.pos)).orElse (fun _ => matched) | return table
  let path := suffix name s!"{site}Prologue"
  let code := suffix path "Checked"
  let atPos := Syntax.mkNumLit (toString j)
  elabCommand (← `(def $path : Template := search_prologue% $src, $stage, $atPos))
  elabCommand (← `(theorem $code : @Ordinary.Prologue $window $path := by check_prologue $window))
  `(@add $window $path $code $table)

def comparisons (src name : Ident) (site : Name) := comparisonsAt src name site none

def visits (src : Ident) (target : String := "chosen") : CommandElabM (Nat × List Fdt.Format.Library.Visit) := do
  let dt ← liftTermElabM (embedded src)
  let some doc := Fdt.Format.decode dt .opaque | throwError "Unsupported DTB structure"
  let info := Fdt.Format.Library.report doc target
  let .found j := info.outcome | throwError "The linked search cannot reach /{target}"
  return (j,info.calls)

/-- Check the target bytes in the kernel even after selecting a candidate.
Only declarations with the same proof dependencies as the linked boot
theorem are eligible for automatic reuse. -/
def find (src : Ident) (kind check : Name) : CommandElabM (Option Name) := do
  let env ← getEnv
  let target := mkConst (← resolveGlobalConstNoOverload src)
  let mut names := #[]
  for (k,c) in env.constants do
    unless c.isDefinition && c.type.isConstOf kind && !k.isInternal &&
        !isPrivateName k && c.levelParams.isEmpty && !c.isUnsafe do continue
    names := names.push k
  if names.isEmpty then return none
  let allowed ← collectAxioms ``Runtime.fromCertifiedStub
  for k in names.qsort Name.quickLt do
    unless ← Archive.permitted allowed k do continue
    let guard := mkApp2 (mkConst check) (mkConst k) target
    let .ok hit := Kernel.whnf env {} guard | continue
    if hit.isConstOf ``Bool.true then return some k
  return none

/-- Only the proof's block count needs choice. The structural checker
and the placement planner are executable independently of this value. -/
def certificate (symbolic : Bool) (name : Ident) (value : Term)
    (dependencies : List Ident := []) : CommandElabM Unit := do
  let names ← dependencies.mapM resolveGlobalConstNoOverload
  let env ← getEnv
  if symbolic || names.any (fun k => isNoncomputable env k) then
    elabCommand (← `(noncomputable def $name := $value))
  else elabCommand (← `(def $name := $value))

end M0.FileChecks.Structural
