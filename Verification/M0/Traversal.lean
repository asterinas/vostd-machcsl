import M0.Certificates.Family.Traversal
import M0.Certificates.Family.FromFile
import M0.Certificates.Generation.Proposals
import Verification.M0.Embedded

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
  proposeCuts (scanMask dt) (Discover.data image dt) (Cut.freeze KA.fdtMemory Discover.start)
    Geometry.DecodeStart.pc

elab "enter_cuts% " src:ident : term => do
  let dt ← embedded src
  proposeCuts (scanMask dt) (Enter.data dt (roBytes image)) (Cut.freeze KA.cpus Enter.initial)
    Buffer.startPC

elab "iterator_cuts% " src:ident ", " index:num ", " parent:num ", " pos:num : term => do
  let dt ← embedded src
  let f := Child.counting (index.getNat == 0)
  -- The initial cursor and parent are inputs. All return values,
  -- including the name and next cursor, are checked at the exit.
  let s : Child.Step := ⟨parent.getNat,pos.getNat,0,0,0⟩
  proposeCuts (scanMask dt) (raw dt (roBytes image) (Child.writable f))
    (Cut.freeze KA.fdtChild (Child.start f s dt)) f.ret

elab "traversal_route% " src:ident : term => do
  proposeRoute image (← embedded src)

macro "prove_traversal " parts:ident " using " window:term : tactic =>
  `(tactic| (
    refine ⟨$parts,by kernel_rfl,?_⟩
    repeat' refine @Family.push $window _ _ _ _ _ _ _ (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

private def suffix (result : Ident) (s : String) := mkIdent (result.getId.appendAfter s)

/-- The shared proof supplies its own exact length. Otherwise use the
length of the checked cuts leading to the RAM decoder. -/
elab "check_memory " src:ident " as " steps:ident ", " proof:ident : command => do
  let tree ← liftTermElabM (embedded src)
  if Pattern.Discovery.fits image tree then
    elabCommand (← `(def $steps := Pattern.Discovery.count))
    elabCommand (← `(theorem $proof : Family.discover image $src $steps = true :=
      Pattern.Discovery.fits_ok (by kernel_rfl)))
  else
    let parts := suffix proof "Cuts"
    elabCommand (← `(private def $parts : List (Nat × Cut) := memory_cuts% $src))
    elabCommand (← `(def $steps : Nat := (List.map Prod.fst $parts).sum))
    elabCommand (← `(theorem $proof : Family.discover image $src $steps = true := by
      refine memoryTrace.checked ?_
      prove_traversal $parts using Stack.Window.deep))

private def enterProof (src r proof : Ident) (tree : File) (q : Child.Route) :
    CommandElabM Unit := do
  if Pattern.Search.fits image tree q.children.parent q.children.start q.lookupBlocks then
    elabCommand (← `(theorem $proof : Family.enter image $src $r = true :=
      Pattern.Search.fits_ok (by kernel_rfl)))
  else
    let parts := suffix proof "Cuts"
    elabCommand (← `(private def $parts : List (Nat × Cut) := enter_cuts% $src))
    elabCommand (← `(theorem $proof : Family.enter image $src $r = true := by
      refine enterTrace.checked ?_
      prove_traversal $parts using Stack.Window.initial))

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
  else
    let parts := suffix proof "Cuts"
    elabCommand (← `(private def $parts : List (Nat × Cut) :=
      iterator_cuts% $src, $index, $parent, $pos))
    elabCommand (← `(private theorem $proof : Family.child image $src $frame $spec = true := by
      refine childTrace.checked ?_
      prove_traversal $parts using Stack.Window.initial))

theorem walkStep {dt : File} {x : Child.Item} {xs : List Child.Item} {first : Bool}
    (head : Family.child image dt (Child.counting first) x.step = true)
    (tail : Family.walk image dt xs false = true) :
    Family.walk image dt (x::xs) first = true :=
  Bool.and_eq_true_iff.mpr ⟨head,tail⟩

elab "check_route " src:ident " as " r:ident ", " entry:ident ", " walk:ident : command => do
  let tree ← liftTermElabM (embedded src)
  let some q := Child.Route.propose image tree
    | throwError "could not infer CPU cursors and child return points"
  elabCommand (← `(def $r : Child.Route := traversal_route% $src))
  enterProof src r entry tree q
  let mut heads := #[]
  for x in q.children.items, i in [:q.children.items.length] do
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
  elabCommand (← `(def $name : Family.Traversal image $src (harts $src) :=
    ⟨$blocks,$r,$search,$entry,$walk,by kernel_rfl⟩))

end M0.FileChecks
