import Verification.M0.Regression.SkipVirtual

/-! The same headers cover both caller PCs, both possible alignments
and the enlarged cpu-map subtree. None of these calls needs an execution
cut, an iterator-body template or a proposed recursive block count. -/
namespace M0.VirtualQueries
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

theorem eightChildren : iterators.accepts dt8 = true := by kernel_rfl

theorem eightWalk :
    Family.walk image dt8 (iterators.schedule dt8 eightChildren).items true = true :=
  iterators.walk dt8 eightChildren

check_route wide as wideRoute, wideEntry, wideWalk

theorem counted : Family.metadata image wide wideRoute.children 8 = true := by kernel_rfl

/-- A matching header cannot authorize a guessed tree boundary. -/
example : (match Queries.Iterator.children dt1 with
    | [] => true
    | x::xs =>
      let shortened := {x with step := {x.step with stop := x.step.stop - 4}}
      Queries.Iterator.covers iterators.headers image dt1 (shortened::xs) true) = false := by
  kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``enteredChildren,``wideWalk,``eightWalk] do
    let some body := (← getConstInfo name).value? (allowOpaque := true)
      | throwError "Missing iterator proof {name}"
    unless body.getUsedConstants.contains ``Structural.Iterators.walk &&
        body.getUsedConstants.contains ``iterators do
      throwError "{name} did not use the structural iterator proof"
  for name in [``Queries.Iterator.execute,``Queries.Iterator.accepted,``Structural.Iterators.filled,
      ``wideEntry,``wideWalk,``eightWalk,``counted] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.VirtualQueries
