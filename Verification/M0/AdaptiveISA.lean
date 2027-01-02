import M0.Certificates.Generation.DirectISA
import Verification.M0.Search.Extensions
import Verification.M0.ScanCache
import Verification.M0.Inspection
import Verification.M0.Search.Saved

/-! Build the checked continuation after a structural /cpus search.
A direct parse has no scan book entry. Repeated properties use the
same per-call validation and scan cache as the selected CPU path. -/
namespace M0.FileChecks.AdaptiveISA
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open Queries.SkipFeature.Direct
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

/-- A relocated strings block can invalidate an imported comparison path.
Try one replacement and check its footprint and proof dependencies using
the same lookup. Discard partial declarations on an unsupported shape. -/
private def reuseOrDerive (lookup : CommandElabM (Option Name))
    (derive : CommandElabM Unit) : CommandElabM (Option Name) := do
  if let some hit ← lookup then return some hit
  let saved ← get
  try
    derive
    unless (← get).messages.hasErrors do
      if let some hit ← lookup then return some hit
  catch ex =>
    if ex.isInterrupt then throw ex
  set saved
  return none

def search? (src name : Ident) : CommandElabM (Option Name) :=
  reuseOrDerive (Structural.extensions? src) do
    let site := Structural.suffix name "Search"
    elabCommand (← `(derive_extension_search $src as $site))

/-- Prepare missing lookup proofs independently. Preserve the shared
fixed-count path where it applies. The traversal still checks each
candidate against the actual target, falling back to cuts on a miss. -/
def prepareTraversal (src root : Ident) : CommandElabM Unit := do
  let dt ← liftTermElabM (embedded src)
  let site := Structural.suffix root
  unless Pattern.Discovery.fits image dt do
    discard <| reuseOrDerive (Structural.memory? src) do
      let name := site "MemorySearch"
      elabCommand (← `(derive_memory $src as $name))
  let cpu ← reuseOrDerive (Structural.processor? src) do
    let name := site "ProcessorSearch"
    elabCommand (← `(derive_cpus $src as $name))
  if cpu.isSome then
    discard <| reuseOrDerive (Structural.iterators? src)
      (Structural.deriveHeaders src (site "IteratorSearch") dt)

/-- A supplied CPU traversal still needs the three independent root searches. -/
def prepareQueries (src root : Ident) : CommandElabM Unit := do
  let dt ← liftTermElabM (embedded src)
  let site := Structural.suffix root
  unless argsFit dt || (← Archive.findQuery src ``Queries.Search.arguments).isSome do
    discard <| reuseOrDerive (Structural.find src ``Structural.Search ``Structural.Search.accepts) do
      let name := site "ChosenSearch"
      elabCommand (← `(derive_chosen $src as $name))
  unless reserveFit dt || (← Archive.findQuery src ``Queries.Search.reservations).isSome do
    discard <| reuseOrDerive (Structural.find src ``Structural.Tables ``Structural.Tables.accepts) do
      let name := site "TableSearch"
      elabCommand (← `(derive_reservations $src as $name))
  unless initrdFit dt || (← Archive.findQuery src ``Queries.Search.initramfs).isSome do
    discard <| reuseOrDerive (Structural.find src ``Structural.Collection ``Structural.Collection.accepts) do
      let name := site "InitrdSearch"
      elabCommand (← `(derive_initrd $src as $name))

def checked (src site p h : Ident) (plan : Schedule) (work : Work) :
    CommandElabM Term := do
  let name := (← getCurrNamespace) ++ p.getId
  let value := toExpr plan
  liftTermElabM do Meta.check value
  liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] (mkConst ``Schedule)
    value (.regular 1) .safe [name]))
  let proof ← ScanCache.check plan.book
  let valid := Structural.suffix h "Schedule"
  let segments := Syntax.mkNumLit (toString work.segments)
  let ordinary := Syntax.mkNumLit (toString work.ordinary)
  logInfo m!"Direct ISA parses {plan.direct}, segments {work.segments}, ordinary blocks {work.ordinary}, cached calls {plan.cached}, shared scans {plan.book.length}"
  elabCommand (← `(theorem $valid :
      Schedule.Valid $p image $src (proposalBudget ($src).size)
        (Structural.Extensions.target $site $src) ⟨$segments,$ordinary⟩ :=
    ⟨$proof,by kernel_rfl⟩))
  ScanCache.record valid plan.book
  elabCommand (← `(theorem $h : ∃ n, FeatureProof image $src n ($p).masks :=
    Schedule.selected (p:=$p) Structural.maskCheck
      (Structural.Extensions.trace $site (by kernel_rfl) (by kernel_rfl)) $valid))
  return ← `(Classical.choose_spec $h)

end M0.FileChecks.AdaptiveISA
