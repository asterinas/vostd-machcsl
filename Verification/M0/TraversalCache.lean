import M0.Certificates.Generation.ChildShape
import M0.Certificates.Generation.LookupShape
import M0.Certificates.Generation.SkipShape
import Verification.M0.Embedded

/-! Remember checked searches, iterator calls and skip_node bodies
across files. Each use needs the original instruction proof and a check
of the new file's masked observations and continuation. -/
namespace M0.FileChecks.TraversalCache
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private inductive Shape where
  | child (x : Pattern.ChildShape)
  | cpus (x : Pattern.LookupShape)
  | ram (x : Pattern.LookupShape)
  | skip (window body : Lean.Expr)

private structure Entry where
  proof : Name
  shape : Shape

private def insert (xs : Array Entry) (x : Entry) : Array Entry :=
  if xs.any (fun y => x.proof == y.proof) then xs else xs.push x

private initialize entries : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun groups => groups.foldl (fun xs ys => ys.foldl insert xs) #[]
    addEntryFn := insert
  }

def children [Monad m] [MonadEnv m] : m (Array Pattern.ChildShape) := do
  return (entries.getState (← getEnv)).filterMap fun e =>
    match e.shape with | .child x => some x | _ => none

def lookups [Monad m] [MonadEnv m] : m (Array Pattern.LookupShape) := do
  return (entries.getState (← getEnv)).filterMap fun e =>
    match e.shape with | .cpus x => some x | _ => none

private def lookup (pick : Shape → Bool) : CommandElabM (Option Ident) := do
  return ((entries.getState (← getEnv)).find? (fun e => pick e.shape)).map fun e => mkCIdent e.proof

private def remember (proof : Ident) (shape : Shape) : CommandElabM Ident := do
  let decl ← resolveGlobalConstNoOverload proof
  modifyEnv (entries.addEntry · ⟨decl,shape⟩)
  return proof

private def num (v : Nat) := Syntax.mkNumLit (toString v)
private def names (name : Ident) :=
  (mkIdent (name.getId.appendAfter "Shape"),mkIdent (name.getId.appendAfter "Checked"))

/-- Only resource management. Longer paths use the existing split
proofs. Previously checked shapes are always eligible for reuse. -/
private def budget := 2*1200

elab "child_shape% " src:ident ", " index:num ", " parent:num ", " pos:num ", "
    stop:num ", " len:num ", " n:num : term => do
  let s : Child.Step := ⟨parent.getNat,pos.getNat,stop.getNat,len.getNat,n.getNat⟩
  match Pattern.ChildShape.generate image (← embedded src) (index.getNat == 0) s with
  | .ok x => return toExpr x
  | .error msg => throwError "{msg}"

/-- Unsupported symbolic arithmetic or a nonmatching observation leaves
the ordinary per-child guarded proof available. -/
def child (src name : Ident) (tree : File) (k : Nat) (s : Child.Step) :
    CommandElabM (Option Ident) := do
  let first := k == 0
  let f := Child.counting first
  if let some proof ← lookup (fun
      | .child x => x.fits image tree f s
      | _ => false) then
    logInfo m!"Reusing a checked /cpus child at offset {s.pos} ({s.blocks} blocks)"
    return some proof
  if budget < s.blocks then return none
  let .ok shape := Pattern.ChildShape.generate image tree first s | return none
  unless shape.checked (Child.counting false) do return none
  let (data,proof) := names name
  elabCommand (← `(private def $data : Pattern.ChildShape :=
    child_shape% $src, $(num k), $(num s.parent), $(num s.pos), $(num s.stop), $(num s.length), $(num s.blocks)))
  elabCommand (← `(theorem $proof : Pattern.ChildShape.checked $data (Child.counting false) = true :=
    by kernel_rfl))
  return some (← remember proof (.child shape))

elab "cpu_shape% " src:ident ", " p:num ", " pos:num ", " n:num : term => do
  match Pattern.LookupShape.generateCpus image (← embedded src) p.getNat pos.getNat n.getNat with
  | .ok x => return toExpr x
  | .error msg => throwError "{msg}"

def cpus (src name : Ident) (tree : File) (q : Child.Route) : CommandElabM (Option Ident) := do
  let p := q.children.parent
  let pos := q.children.start
  let n := q.lookupBlocks
  if let some proof ← lookup (fun
      | .cpus x => x.cpus image tree p pos n
      | _ => false) then
    logInfo m!"Reusing a checked /cpus lookup ({n} blocks)"
    return some proof
  if budget < n then return none
  let .ok x := Pattern.LookupShape.generateCpus image tree p pos n | return none
  unless x.cpuCode do return none
  let (data,proof) := names name
  elabCommand (← `(private def $data : Pattern.LookupShape :=
    cpu_shape% $src, $(num p), $(num pos), $(num n)))
  elabCommand (← `(theorem $proof : Pattern.LookupShape.cpuCode $data = true :=
    by kernel_rfl))
  return some (← remember proof (.cpus x))

elab "ram_shape% " src:ident : term => do
  match Pattern.LookupShape.generateRam image (← embedded src) budget with
  | .ok x => return toExpr x
  | .error msg => throwError "{msg}"

def ram (src name : Ident) (tree : File) : CommandElabM (Option (Ident × Nat)) := do
  for e in entries.getState (← getEnv) do
    if let .ram x := e.shape then
      if x.ram image tree then
        logInfo m!"Reusing a checked memory lookup ({x.blocks} blocks)"
        return some (mkCIdent e.proof,x.blocks)
  -- A search that crosses multiple CPUs benefits from per-sibling
  -- proofs when the count changes. Give those segments priority.
  if let some t := Fdt.parse tree then
    if 1 < (t.children.filter (·.named "cpu")).length &&
        Fdt.word tree 8 + Family.Queries.firstChild tree < (Family.bank tree).start then
      return none
  let .ok x := Pattern.LookupShape.generateRam image tree budget | return none
  unless x.ramCode do return none
  let (data,proof) := names name
  elabCommand (← `(private def $data : Pattern.LookupShape := ram_shape% $src))
  elabCommand (← `(theorem $proof : Pattern.LookupShape.ramCode $data = true :=
    by kernel_rfl))
  return some (← remember proof (.ram x),x.blocks)

/-- Use the quoted symbolic body, including its finite observations,
as a lookup key. Recheck those observations at the target offsets. -/
def knownSkips : Elab.Term.TermElabM (Pattern.SkipShape → Bool) := do
  let keys := (entries.getState (← getEnv)).filterMap fun e =>
    match e.shape with | .skip _ x => some x | _ => none
  if keys.isEmpty then return fun _ => false
  return fun x => keys.contains (toExpr x)

private def bodies (group : Ident) : CommandElabM (Array Lean.Expr) :=
  liftTermElabM do
    let decl ← resolveGlobalConstNoOverload group
    let pair ← MachCSL.Tactic.closedWHNF (mkConst decl)
    let mut xs ← MachCSL.Tactic.closedWHNF pair.appArg!
    let mut result := #[]
    while xs.isAppOf ``List.cons do
      result := result.push xs.getAppArgs[1]!
      xs ← MachCSL.Tactic.closedWHNF xs.appArg!
    unless xs.isAppOf ``List.nil do throwError "Expected a list of skipped subtrees"
    return result

/-- Share only instruction proofs. The final list proof refers to the
new search proposal, so even a wrong cache key cannot bypass the checks. -/
def proveSkips (group code : Ident) (frame : Term) : CommandElabM Unit := do
  let window ← liftTermElabM (Elab.Term.elabTermEnsuringType frame (some (mkConst ``Stack.Window)))
  let xs ← bodies group
  let mut heads := #[]
  for x in xs, i in [:xs.size] do
    if let some h ← lookup (fun
        | .skip w y => w == window && y == x
        | _ => false) then
      logInfo m!"Reusing a checked skip_node body from {h.getId}"
      heads := heads.push h
    else
      let h := mkIdent (code.getId.appendAfter s!"Step{i}")
      elabCommand (← `(theorem $h :
        @Pattern.SkipShape.checked $frame
          ((Prod.snd $group).get ⟨$(num i),by decide +kernel⟩) = true := by kernel_rfl))
      heads := heads.push (← remember h (.skip window x))
  let mut proof ← `(rfl)
  for h in heads.reverse do
    proof ← `(@Pattern.SkipShape.cons $frame _ _ $h $proof)
  elabCommand (← `(private theorem $code :
    @Pattern.SkipShape.valid $frame (Prod.snd $group) = true := $proof))

end M0.FileChecks.TraversalCache
