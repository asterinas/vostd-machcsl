import Verification.M0.Search.Children
import Verification.M0.Search.Memory
import M0.Certificates.Family.Traversal
import M0.Certificates.Family.FromFile
import M0.Certificates.Generation.Proposals
import M0.Certificates.Family.Queries.Segments.Link
import Verification.M0.TraversalCache

/-! Combine the fast paths with file-specific execution. A miss in any
lookup or child call does not invalidate the other shared proofs.
A proposed route has to agree with both the machine and the decoder. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open Allocation Allocation.Processors M0.Early M0.Mapped
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "memory_cuts% " src:ident : term => do
  let dt ← embedded src
  letI : Stack.Window := Stack.Window.deep
  proposeSkipCuts dt (← TraversalCache.knownSkips) _ _ (Cut.freeze KA.fdtMemory Discover.start) Geometry.DecodeStart.pc
    (Queries.Segments.names dt (Discover.data image dt))

elab "enter_cuts% " src:ident : term => do
  let dt ← embedded src
  proposeSkipCuts dt (← TraversalCache.knownSkips) _ _ (Cut.freeze KA.cpus Enter.initial) Buffer.startPC
    (Queries.Segments.names dt (Enter.data dt (roBytes image)))

elab "iterator_cuts% " src:ident ", " index:num ", " parent:num ", " pos:num : term => do
  let dt ← embedded src
  let f := Child.counting (index.getNat == 0)
  -- The initial cursor and parent are inputs. All return values,
  -- including the name and next cursor, are checked at the exit.
  let s : Child.Step := ⟨parent.getNat,pos.getNat,0,0,0⟩
  proposeSkipCuts dt (← TraversalCache.knownSkips) _ _ (Cut.freeze KA.fdtChild (Child.start f s dt)) f.ret
    (Queries.Segments.names dt (raw dt (roBytes image) (Child.writable f)))

elab "traversal_route% " src:ident : term => do
  proposeRoute image (← embedded src) (← TraversalCache.children) (← TraversalCache.lookups)

private def children (dt : File) (cached : Array Pattern.ChildShape) :=
  Child.Route.proposeChildren image dt (Queries.parent dt) (Queries.firstChild dt) (cached := cached)

elab "structural_children% " src:ident : term => do
  let some schedule := children (← embedded src) (← TraversalCache.children)
    | throwError "Could not reconstruct the children of /cpus"
  return toExpr schedule

/-- Each step discharges one guarded cut, using either the ordinary
interpreter or the exact segment rule for this search. -/
macro "check_traversal_steps " tacticStep:term : tactic =>
  `(tactic| (
    repeat' refine $tacticStep (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

macro "prove_traversal " parts:ident " using " tacticStep:term : tactic =>
  `(tactic| (
    refine ⟨$parts,by kernel_rfl,?_⟩
    check_traversal_steps $tacticStep))

private def suffix (result : Ident) (s : String) := mkIdent (result.getId.appendAfter s)

/-- Store the cuts and the reusable sibling bodies together. Each
body gets one kernel proof regardless of how often the loop uses it. -/
def checkPieces (parts : Ident) (frame producer : Term) : CommandElabM Ident := do
  let group := suffix parts "Group"
  let code := suffix parts "Code"
  elabCommand (← `(private def $group : List (Nat × Cut) × List Pattern.SkipShape := $producer))
  elabCommand (← `(private def $parts := Prod.fst $group))
  TraversalCache.proveSkips group code frame
  return code

/-- Scheduled proofs can pass their existing rule directly. -/
def checkedStep (src : Ident) (frame mask data fixed rule : Term)
    (pieces : Option Ident := none) : CommandElabM Term := do
  match pieces with
  | none => `(@Queries.Segments.push $frame _ _ $rule)
  | some code => `(@Queries.Segments.push $frame _ _
      (@Pattern.SkipShape.rule $frame _ $code $src $mask $data $fixed $rule))

private def searchStep (src parts : Ident) (frame data fixed producer : Term) :
    CommandElabM Term := do
  let code ← checkPieces parts frame producer
  let mask ← `(scanMask $src)
  let rule ← `(@Queries.Segments.names $frame $src $data rfl rfl $mask)
  checkedStep src frame mask data fixed rule code

/-- Use the shared length or the structural lookup before collecting
any file-specific cuts leading to the RAM decoder. -/
elab "check_memory " src:ident " as " steps:ident ", " proof:ident : command => do
  let tree ← liftTermElabM (embedded src)
  if Pattern.Discovery.fits image tree then
    elabCommand (← `(def $steps := Pattern.Discovery.count))
    elabCommand (← `(theorem $proof : Family.discover image $src $steps = true :=
      Pattern.Discovery.fits_ok (by kernel_rfl)))
  else if let some candidate ← Structural.memory? src then
    Structural.lookupMemory src steps proof candidate
  else if let some (code,n) ← TraversalCache.ram src proof tree then
    let count := Syntax.mkNumLit (toString n)
    elabCommand (← `(def $steps : Nat := $count))
    elabCommand (← `(theorem $proof : Family.discover image $src $steps = true :=
      Pattern.LookupShape.discover $code (by kernel_rfl)))
  else
    let parts := suffix proof "Cuts"
    let step ← searchStep src parts (← `(Stack.Window.deep)) (← `(Discover.data image $src))
      (← `(Queries.discover_independent image $src)) (← `(memory_cuts% $src))
    elabCommand (← `(def $steps : Nat := (List.map Prod.fst $parts).sum))
    elabCommand (← `(theorem $proof : Family.discover image $src $steps = true := by
      refine memoryTrace.checked ?_
      prove_traversal $parts using $step))

private def enterProof (src r proof : Ident) (tree : File) (q : Child.Route) :
    CommandElabM Unit := do
  if Pattern.Search.fits image tree q.children.parent q.children.start q.lookupBlocks then
    elabCommand (← `(theorem $proof : Family.enter image $src $r = true :=
      Pattern.Search.fits_ok (by kernel_rfl)))
  else if let some code ← TraversalCache.cpus src proof tree q then
    elabCommand (← `(theorem $proof : Family.enter image $src $r = true :=
      Pattern.LookupShape.enter $code (by kernel_rfl)))
  else
    let parts := suffix proof "Cuts"
    let step ← searchStep src parts (← `(Stack.Window.initial)) (← `(Enter.data $src (roBytes image)))
      (← `(Queries.discover_independent image $src)) (← `(enter_cuts% $src))
    elabCommand (← `(theorem $proof : Family.enter image $src $r = true := by
      refine enterTrace.checked ?_
      prove_traversal $parts using $step))

private def childProof (src proof : Ident) (tree : File) (k : Nat) (step : Child.Step) :
    CommandElabM Unit := do
  let parent := Syntax.mkNumLit (toString step.parent)
  let pos := Syntax.mkNumLit (toString step.pos)
  let stop := Syntax.mkNumLit (toString step.stop)
  let len := Syntax.mkNumLit (toString step.length)
  let blocks := Syntax.mkNumLit (toString step.blocks)
  let index := Syntax.mkNumLit (toString k)
  let spec ← `((⟨$parent,$pos,$stop,$len,$blocks⟩ : Child.Step))
  let first ← if k == 0 then `(true) else `(false)
  let frame ← `(Child.counting $first)
  if Pattern.shared image tree (k == 0) step then
    elabCommand (← `(private theorem $proof : Family.child image $src $frame $spec = true :=
      Pattern.shared_ok (by kernel_rfl)))
  else if let some code ← TraversalCache.child src proof tree k step then
    elabCommand (← `(private theorem $proof : Family.child image $src $frame $spec = true :=
      Pattern.ChildShape.counting $code (by kernel_rfl)))
  else
    let parts := suffix proof "Cuts"
    let tacticStep ← searchStep src parts (← `(Stack.Window.initial))
      (← `(raw $src (roBytes image) (Child.writable $frame)))
      (← `(Queries.raw_independent $src (roBytes image) (Child.writable $frame)))
      (← `(iterator_cuts% $src, $index, $parent, $pos))
    elabCommand (← `(private theorem $proof : Family.child image $src $frame $spec = true := by
      refine childTrace.checked ?_
      prove_traversal $parts using $tacticStep))

theorem walkStep {dt : File} {x : Child.Item} {xs : List Child.Item} {first : Bool}
    (head : Family.child image dt (Child.counting first) x.step = true)
    (tail : Family.walk image dt xs false = true) :
    Family.walk image dt (x::xs) first = true :=
  Bool.and_eq_true_iff.mpr ⟨head,tail⟩

elab "check_route " src:ident " as " r:ident ", " entry:ident ", " walk:ident : command => do
  let tree ← liftTermElabM (embedded src)
  let candidate ← Structural.processor? src
  if let some processors := candidate then
    if let some heads ← Structural.iterators? src then
      return ← Structural.iteratorRoute src r entry walk processors heads
  let schedule ← if let some candidate := candidate then do
    let some steps := children tree (← TraversalCache.children)
      | throwError "Could not reconstruct the children of /cpus"
    Structural.entry src r entry candidate (← `(structural_children% $src))
    pure steps
  else do
    let some q := Child.Route.propose image tree (cached := ← TraversalCache.children)
        (lookups := ← TraversalCache.lookups)
      | throwError "could not infer CPU cursors and child return points"
    elabCommand (← `(def $r : Child.Route := traversal_route% $src))
    enterProof src r entry tree q
    pure q.children
  let mut heads := #[]
  for x in schedule.items, i in [:schedule.items.length] do
    let h := suffix walk s!"Step{i}"
    childProof src h tree i x.step
    heads := heads.push h
  let mut proof ← `(rfl)
  for h in heads.reverse do
    proof ← `(walkStep $h $proof)
  elabCommand (← `(theorem $walk : Family.walk image $src (Child.Route.children $r).items true = true :=
    $proof))

elab "check_traversal " src:ident " as " name:ident : command => do
  let blocks := suffix name "Blocks"
  let search := suffix name "Memory"
  let r := suffix name "Route"
  let entry := suffix name "Enter"
  let walk := suffix name "Children"
  elabCommand (← `(check_memory $src as $blocks, $search))
  elabCommand (← `(check_route $src as $r, $entry, $walk))
  Structural.certificate false name (← `(show Family.Traversal image $src (harts $src) from
    ⟨$blocks,$r,$search,$entry,$walk,by kernel_rfl⟩)) [blocks,r]

end M0.FileChecks
