import Verification.M0.Search.Virtual
import Verification.M0.SelectedParts
import Verification.M0.Fixtures

/-! Exercise the actual extension initializer, including the return
to extensionInit after a structural search and the subsequent scans. -/
namespace M0.VirtualQueries
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "check_extension_return " src:ident " as " p:ident ", " h:ident : command => do
  let (_,used) ← selectedProof src p h
  unless used do throwError "The /cpus lookup for ISA initialization fell back to replay"

open scoped BoundedISA in
check_extension_return dt1 as probes, verified

/-- Every direct child, including cpu-map, is discharged by the recursive
contract. The prefix-only implementation would record zero such calls. -/
theorem skipped : probes.calls = (Queries.Iterator.children dt1).length ∧ 0 < probes.calls :=
  ⟨by kernel_rfl,by decide +kernel⟩

/-- All four searches over the CPU property list use the common
NodeProperty::parse ABI on this fixture. -/
theorem parsed : probes.properties = 30 := by kernel_rfl

theorem probesReturn : ∃ n, Feature.Verified image dt1 n probes.masks := by
  obtain ⟨n,h⟩ := verified
  exact ⟨n,h (Agreement.refl _ _)⟩

run_cmd do
  let some body := (← getConstInfo ``verified).value? (allowOpaque := true)
    | throwError "Missing extension search proof"
  unless body.getUsedConstants.contains ``Queries.SkipFeature.selected &&
      body.getUsedConstants.contains ``Structural.Extensions.trace &&
      body.getUsedConstants.contains ``extensions do
    throwError "Expected the virtual machine's structural extension search"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``Queries.SkipFeature.resumed,``Queries.SkipFeature.Chain.completes,
      ``Queries.SkipFeature.property_verified,``parsed,``skipped,``probesReturn] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.VirtualQueries
