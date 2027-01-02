import Verification.M0.AdaptiveISA
import M0.Certificates.Generation.SelectedParts
import Verification.M0.Search.Extensions
import Verification.M0.ScanCache
import Verification.M0.Traverse

/-! Verify a mixed-width status script. The terms name exact cuts from
the ELF. The generator neither certifies a path nor chooses the count
observed by the memory allocator. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

macro "check_mixed_choice" : tactic =>
  `(tactic| (
    refine ⟨by decide +kernel,by check_isa_parts,?_,by check_isa_parts⟩
    advance_isa_parts
    exact ⟨by kernel_rfl,by kernel_rfl,by intro incoming; kernel_rfl⟩))

private def sequenceProof (p : Feature.Mixed.Script) : CommandElabM Term := do
  let mut proof ← `(Feature.Mixed.Sequence.done (by decide +kernel))
  let mut last := true
  for x in p.steps.reverse do
    let tail := proof
    proof ← match x with
      | .span .. => `(Feature.Mixed.Sequence.more (by check_isa_parts) $tail)
      | .scan .. => `(Feature.Mixed.Sequence.more
          (by change Feature.Mixed.ScanRef.check _ _ _ _ _ _ = true; kernel_rfl) $tail)
      | .intersect .. => `(Feature.Mixed.Sequence.more (by intro incoming; kernel_rfl) $tail)
      | .choice .. =>
        if last then `(Feature.Mixed.Sequence.last (by check_mixed_choice))
        else `(Feature.Mixed.Sequence.more (by check_mixed_choice) $tail)
    last := false
  return proof

private def script (tree : File) : Term.TermElabM Feature.Mixed.Script := do
  match Feature.Mixed.propose image tree (← ScanCache.pool) with
  | .error msg => throwError "{msg}"
  | .ok p => return p

elab "mixed_loop% " src:ident : term => return toExpr (← script (← embedded src))

elab "check_mixed_loop " src:ident " as " p:ident ", " h:ident : command => do
  let plan ← liftTermElabM do script (← embedded src)
  let proof ← sequenceProof plan
  let checked ← ScanCache.check plan.book
  let slots := plan.steps.filterMap fun | .choice r => some r.pos | _ => none
  logInfo m!"Checking {plan.book.length} shared ISA scans and editable status offsets {slots}"
  elabCommand (← `(def $p : Feature.Mixed.Script := mixed_loop% $src))
  elabCommand (← `(theorem $h : Feature.Mixed.Script.valid image $src $p :=
    ⟨$checked,by check_isa_parts,$proof⟩))
  ScanCache.record h plan.book

/-- Check the same traversal and RAM discovery obligations regardless
of how the ISA scan was established. Keep each expensive query in a
separate declaration so its proof can be checked independently. -/
def certifyTraversal (src file root : Ident) (isa : Term)
    (chosen : Bool := false) : CommandElabM Unit := do
  let decl := fun (suffix : String) => mkIdent (root.getId.appendAfter suffix)
  let t := decl "Traversal"
  let a := decl "Arguments"
  let b := decl "Reservations"
  let d := decl "Initrd"
  let c := decl "Certificate"
  AdaptiveISA.prepareTraversal src root
  elabCommand (← `(check_traversal $src as $t))
  let symbolic ← checkSearches src a b d
  Structural.certificate (symbolic || chosen) c (← `(Traversal.certificate $t $a ⟨by decide +kernel,$b,$d⟩
    (by kernel_rfl) $isa)) [t]
  elabCommand (← `(theorem $file : BootFile $src := BootFile.of_searches $c))

def proposeSelected (src : Ident) (limit : Option Nat := none) :
    Term.TermElabM Feature.Mixed.Selected := do
  let tree ← embedded src
  let plan := Feature.Mixed.Selected.propose image tree (← ScanCache.pool)
  let bounded := match limit with
    | none => plan
    | some n => plan.bind (fun p => p.partition image tree n)
  match bounded with
  | .error msg => throwError "{msg}"
  | .ok p => return p

private def resumedInput (src site : Ident) : Term.TermElabM (File × Cut) := do
  let tree ← embedded src
  let first ← Structural.proposedReturn tree (← resolveGlobalConstNoOverload site)
  return (tree,first)

private def resumedPlan (tree : File) (first : Cut) (pool : Array Feature.Mixed.Scan)
    (limit : Option Nat) : Term.TermElabM Queries.SkipFeature.Plan := do
  match Queries.SkipFeature.propose image tree pool first limit with
  | .error msg => throwError "{msg}"
  | .ok p => return p

def proposeResumed (src site : Ident) (limit : Option Nat := none) :
    Term.TermElabM Queries.SkipFeature.Plan := do
  let (tree,first) ← resumedInput src site
  resumedPlan tree first (← ScanCache.pool) limit

elab "selected_loop% " src:ident : term => return toExpr (← proposeSelected src)

private def checkSelected (src p h : Ident) : CommandElabM Unit := do
  let plan ← liftTermElabM do proposeSelected src
  let checked ← ScanCache.check plan.book
  logInfo m!"Checking {plan.visits.length} selected ISA probes from {plan.book.length} shared scans, resulting masks ({plan.masks.low}, {plan.masks.high})"
  elabCommand (← `(def $p : Feature.Mixed.Selected := selected_loop% $src))
  elabCommand (← `(theorem $h : Feature.Mixed.Selected.valid image $src $p := by
    refine ⟨$checked,?_⟩
    repeat' first
      | refine Feature.Mixed.Selected.Chain.more (by check_isa_parts) ?_
      | exact Feature.Mixed.Selected.Chain.done (by check_isa_parts)))
  ScanCache.record h plan.book

private def checkResumed (src site p h : Ident) (plan : Queries.SkipFeature.Plan) :
    CommandElabM Unit := do
  -- Materialize the proposed cuts once. The kernel checks both the closed
  -- data definition and the following execution theorem.
  let name := (← getCurrNamespace) ++ p.getId
  let value := toExpr plan
  -- Check component expressions before the aggregate. In particular each
  -- saved register and stack value must have the expected representation.
  liftTermElabM do
    for step in plan.steps do
      if let .piece ops t := step then
        for op in ops do Meta.check (toExpr op)
        Meta.check (toExpr t.pc)
        for reg in t.regs do Meta.check (toExpr reg)
        for cell in t.cells do Meta.check (toExpr cell)
        Meta.check (toExpr t.regs)
        Meta.check (toExpr t.cells)
        Meta.check (toExpr t)
      Meta.check (toExpr step)
    Meta.check value
  liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] (mkConst ``Queries.SkipFeature.Plan)
    value (.regular 1) .safe [name]))
  let checked ← ScanCache.check plan.book
  logInfo m!"Checking {plan.probes} selected ISA probes from {plan.book.length} shared scans with {plan.walks} iterator steps, {plan.children.length} name checks, {plan.usableCalls} usableHarts calls, {plan.singleSkips} individual skips, {plan.searches.length} CPU property searches, {plan.properties} property reads, {plan.strings} value strings and {plan.byteLoops} byte loops ({plan.ordinaryBlocks} ordinary blocks including {plan.fallbackBlocks} fallback blocks, {plan.sharedBlocks} shared scan blocks), resulting masks ({plan.masks.low}, {plan.masks.high})"
  elabCommand (← `(theorem $h :
      Queries.SkipFeature.Plan.valid $p image $src (Structural.Extensions.target $site $src) := by
    refine ⟨$checked,?_⟩
    repeat' first
      | refine Queries.SkipFeature.Chain.piece (by as_aux_lemma => kernel_rfl) ?_
      | refine Queries.SkipFeature.Chain.scan (by as_aux_lemma => kernel_rfl) ?_
      | exact Queries.SkipFeature.Chain.done (by decide +kernel)))
  ScanCache.record h plan.book

elab "check_selected_loop " src:ident " as " p:ident ", " h:ident : command =>
  checkSelected src p h

/-- Prefer direct ISA property contracts after a checked /cpus lookup.
The original plan remains available when its outer phases do not
compose with the direct parser, including non-ASCII strings. -/
def selectedProof (src p h : Ident) : CommandElabM (Term × Bool) := do
  let some name ← AdaptiveISA.search? src p | do
    checkSelected src p h
    return (← `(Feature.Mixed.Selected.evidence $h),false)
  let library := mkCIdent name
  logInfo m!"Checking the extension initializer's /cpus call structurally with {name}"
  let (tree,start) ← liftTermElabM do resumedInput src library
  let pool ← ScanCache.pool
  let limit := some 600
  if let some (schedule,cost) := Queries.SkipFeature.Direct.choose image tree start pool limit then
    return (← AdaptiveISA.checked src library p h schedule cost,true)
  let plan ← liftTermElabM do resumedPlan tree start pool limit
  let rest := Structural.suffix h "Continuation"
  checkResumed src library p rest plan
  elabCommand (← `(theorem $h : ∃ n, FeatureProof image $src n ($p).masks :=
    Queries.SkipFeature.selected (p:=$p) Structural.maskCheck
      (Structural.Extensions.trace $library (by kernel_rfl) (by kernel_rfl)) $rest))
  return (← `(Classical.choose_spec $h),true)

def selectedBoot (src file : Ident) : CommandElabM Unit := do
  let p := mkIdent (file.getId.appendAfter "ISA")
  let h := mkIdent (file.getId.appendAfter "Valid")
  let (isa,structural) ← selectedProof src p h
  certifyTraversal src file file isa structural

def mixedBoot (src file : Ident) (profile : Option Ident := none) : CommandElabM Unit := do
  let root := profile.getD file
  let decl := fun (suffix : String) => mkIdent (root.getId.appendAfter suffix)
  let p := decl "ISA"
  let h := decl "Valid"
  let c := decl "Certificate"
  elabCommand (← `(check_mixed_loop $src as $p, $h))
  certifyTraversal src file root (← `(Feature.Mixed.Script.evidence $h (by kernel_rfl)))
  if let some name := profile then
    elabCommand (← `(theorem $name : Family.Mixed.Profile image $src
        (Family.Certificate.route $c).children $p := Family.Mixed.profile $c $h))

theorem BootFile.of_mixed {src dt : File} {q : Child.Schedule} {p : Feature.Mixed.Script}
    (profile : Family.Mixed.Profile image src q p)
    (ok : Family.Mixed.accepts image src dt q p = true) : BootFile dt :=
  profile ok

end M0.FileChecks
