import Verification.M0.Library
import Verification.M0.GuardedTraversal
import Verification.M0.TraversalProfile
import Verification.M0.BoundedRuns
import Verification.M0.ObservedCache
import M0.Certificates.Family.Observed.Extract

/-! Select imported evidence by the statement Lean has checked. The
dispatcher can propose a source only. The file proof rechecks the target
mask, status branch or independent launch condition. -/
namespace M0.FileChecks.Archive
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

inductive Kind where
  | exactFile | observed | uniform | mixed | ready | layout | certificate | traversal | fields
  deriving BEq, Ord

structure Source where
  kind : Kind
  base : Name
  proof : Name

private def source? (k : Name) (c : ConstantInfo) : Option Source := do
  match c with
  | .defnInfo _ | .thmInfo _ => pure ()
  | _ => none
  let t := c.type
  let (kind,i) ←
    if t.isAppOfArity ``BootFile 1 then some (Kind.exactFile,0)
    else if t.isAppOfArity ``Observed.Profile 2 then some (.observed,1)
    else if t.isAppOfArity ``Uniform 2 then some (.uniform,1)
    else if t.isAppOfArity ``Family.Mixed.Profile 4 then some (.mixed,1)
    else if t.isAppOfArity ``FromFile.Ready 3 then some (.ready,1)
    else if t.isAppOfArity ``LayoutFits 1 then some (.layout,0)
    else if t.isAppOfArity ``Family.Certificate 4 then some (.certificate,1)
    else if t.isAppOfArity ``Traversal 3 then some (.traversal,1)
    else if t.isAppOfArity ``Traversal.Fields.Cache 3 then some (.fields,1)
    else none
  guard (!k.isInternal && !isPrivateName k && c.levelParams.isEmpty && !c.isUnsafe)
  let args := t.getAppArgs
  guard (i == 0 || args[0]!.isConstOf ``image)
  let src := args[i]!
  let .const base [] := src | none
  guard (!base.isInternal && !isPrivateName base)
  guard (kind != .certificate || args[2]! == mkApp (mkConst ``FromFile.harts) src)
  return ⟨kind,base,k⟩

def sources (env : Environment) : Array Source := Id.run do
  let mut out := #[]
  for (name,c) in env.constants do
    if let some candidate := source? name c then out := out.push candidate
  return out.qsort fun a b =>
    if a.kind == b.kind then Name.quickLt a.proof b.proof else compare a.kind b.kind == .lt

/-- Kernel reduction here is just a dispatch hint. On a miss the
ordinary proof generator remains available. The generated theorem
must check the same test without trusting this routine. -/
def reduces [Monad m] [MonadEnv m] (e : Lean.Expr) (ctor : Name) : m Bool := do
  let .ok v := Kernel.whnf (← getEnv) {} e | return false
  return v.isAppOf ctor

/-- Deriving a uniform proof from a checked layout needs the same four
conditions as an explicitly declared profile. A layout can still serve
its own target when one of these conditions fails. -/
def uniform? {src : File} {p : Feature.Plan} (ready : FromFile.Ready image src p) :
    Option (PLift (Uniform image src)) := do
  if ok : parserClear (scanMask src) src = true ∧
      Raw.inventory src = true ∧
      Feature.Choices.coveredWith image src src (scanMask src) p.rounds (FromFile.route src).children = true ∧
      (∀ i ∈ Feature.Canonical.offsets src, ∀ b,
        Fdt.cstr (Feature.paint src i b) i 5 = some (Raw.label b)) then
    return ⟨Uniform.of_ready ready ok.1 ok.2.1 ok.2.2.1 ok.2.2.2⟩
  none

private def cpuMatches (target : Name) (q : Lean.Expr) : CommandElabM Bool := do
  let img := mkConst ``image
  let file := mkConst target
  let items := mkApp3 (mkConst ``Family.schedule) img file q
  let n := mkApp (mkConst ``FromFile.harts) file
  reduces (mkApp4 (mkConst ``Family.metadata) img file items n) ``Bool.true

private def applicable (c : Source) (dt : File) (target : Name) :
    CommandElabM (Option Bool) := do
  if c.base == target && (c.kind == .exactFile || c.kind == .ready || c.kind == .layout) then
    return some true
  -- A separate module may certify an abstract or opaque file. Only
  -- readable source bytes can be compared by this dispatcher.
  let some src ← liftTermElabM (observing? (embedded (mkCIdent c.base))) | return none
  if src.size != dt.size then return none
  match c.kind with
  | .exactFile => return if src.chunks == dt.chunks then some true else none
  | .traversal | .fields =>
    if Feature.Canonical.accepts image dt (Feature.Canonical.offsets dt) then return none
    -- Only the checked source can specify which additional fields its
    -- machine code avoided. Test the very proposal used by using_traversal.
    let derive := if c.kind == .traversal then ``Traversal.derive else ``Traversal.Fields.Cache.derive
    let file := mkConst target
    let proposal ← liftTermElabM (Meta.mkAppM derive
      #[mkConst ``image,file,mkApp (mkConst ``FromFile.harts) file,mkConst c.proof])
    return if ← reduces proposal ``Option.some then some false else none
  | .uniform => return if Raw.compatible src dt then some true else none
  | .ready | .layout =>
    if !Raw.compatible src dt then return none
    let h := if c.kind == .layout then
        mkApp2 (mkConst ``LayoutFits.ready) (mkConst c.base) (mkConst c.proof)
      else mkConst c.proof
    let proposal ← liftTermElabM (Meta.mkAppM ``uniform? #[h])
    return if ← reduces proposal ``Option.some then some true else none
  | .mixed =>
    if !Observed.sameLayout src dt then return none
    let args := (← getConstInfo c.proof).type.getAppArgs
    let hit ← reduces (mkApp5 (mkConst ``Family.Mixed.accepts) (mkConst ``image) (mkConst c.base)
      (mkConst target) args[2]! args[3]!) ``Bool.true
    return if hit then some true else none
  | .observed | .certificate =>
    let full := Observed.accepts src dt
    if !full && !Observed.sameLayout src dt then return none
    if c.kind == .certificate then
      let args := (← getConstInfo c.proof).type.getAppArgs
      let valid ← reduces (mkApp4 (mkConst ``Observed.Profile.extract) (mkConst ``image)
        (mkConst c.base) args[3]! (mkConst c.proof)) ``Option.some
      if !valid then return none
    if !full then
      let q ← liftTermElabM do
        if c.kind == .observed then
          Meta.mkAppM ``Observed.Profile.children #[mkConst c.proof]
        else
          let r ← Meta.mkAppM ``Family.Certificate.route #[mkConst c.proof]
          Meta.mkAppM ``Child.Route.children #[r]
      unless ← cpuMatches target q do return none
    return some full

/-- Prefer an exact selected trace or a proof covering every required
branch. A changed status or a partial proof needs a fresh ISA probe. -/
def find (src : Ident) (dt : File) : CommandElabM (Option Source) := do
  let target ← resolveGlobalConstNoOverload src
  let allowed ← collectAxioms ``Runtime.fromCertifiedStub
  let mut changed := none
  for c in sources (← getEnv) do
    -- These two candidates cannot improve an earlier partial match.
    if changed.isSome && (c.kind == .traversal || c.kind == .fields) then continue
    let some full ← applicable c dt target | continue
    unless ← permitted allowed c.proof do continue
    if full then return some c
    if changed.isNone then changed := some c
  return changed

private def emitUniform (base proof src name : Ident) : CommandElabM Unit := do
  let layouts := mkIdent (name.getId.appendAfter "Layouts")
  elabCommand (← `(private theorem $layouts : VerifiedLayouts image [$base] :=
    VerifiedLayouts.single $proof))
  verifyInput src #[base] layouts name fun file =>
    do elabCommand (← `(theorem $file : BootFile $src := BootFile.of_profile $proof (by kernel_rfl)))

def emit (c : Source) (src name : Ident) : CommandElabM Unit := do
  let base := mkCIdent c.base
  let proof := mkCIdent c.proof
  logInfo m!"Reusing {c.proof} for {src.getId.eraseMacroScopes}"
  match c.kind with
  | .exactFile => emitCachedInput src name proof
  | .uniform => emitUniform base proof src name
  | .ready | .layout =>
    let ready ← if c.kind == .layout then `(LayoutFits.ready $proof) else `($proof:ident)
    if c.base == (← resolveGlobalConstNoOverload src) then
      return ← emitCachedInput src name (← `(BootFile.of_ready $ready))
    let u := mkIdent (name.getId.appendAfter "Uniform")
    elabCommand (← `(private theorem $u : Uniform image $base :=
      ((uniform? $ready).get (by kernel_rfl)).down))
    emitUniform base u src name
  | .traversal | .fields =>
    elabCommand (← `(open scoped M0.FileChecks.BoundedISA M0.FileChecks.BoundedSearch in
      verify_input $src using_traversal $proof as $name))
  | .mixed =>
    elabCommand (← `(verify_input $src using_restricted $base, $proof as $name))
  | .observed | .certificate =>
    let profile ← if c.kind == .certificate then do
      let p := mkIdent (name.getId.appendAfter "Observed")
      elabCommand (← `(private def $p := (Observed.Profile.extract $proof).get (by kernel_rfl)))
      pure p
    else pure proof
    elabCommand (← `(open scoped M0.FileChecks.BoundedISA in
      verify_input $src using_observed [$base => $profile] as $name))

end M0.FileChecks.Archive
