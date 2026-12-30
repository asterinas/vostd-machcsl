import Verification.M0.Automatic
import Verification.M0.Regression.QuerySuffix

/-! Leave the choice of proof to the ordinary dispatcher. The resource
traversal comes from the shorter tree. The argument and initrd queries
come from the padded tree. The new reservation path is checked locally. -/
namespace M0.QuerySuffix
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

-- Both trees decode the same resources. Moving the padding before
-- /chosen must invalidate both saved calls.
example : Runtime.discover hidden = Runtime.discover target := by kernel_rfl

run_cmd do
  for (kind,proof) in [(``Queries.Search.arguments,``args),(``Queries.Search.initramfs,``rd)] do
    unless (← Archive.findQuery (mkCIdent ``target) kind) == some proof do
      throwError "Missing saved query {proof}"
    if (← Archive.findQuery (mkCIdent ``hidden) kind).isSome then
      throwError "Saved query escaped its guard"
  if (← Archive.findQuery (mkCIdent ``target) ``Queries.Search.reservations).isSome then
    throwError "The reservation query needs a new proof"

verify_input target as launch

example : launchPlan.map (·.resources) = some ⟨⟨0x80000000,0x08000000⟩,[0]⟩ := by kernel_rfl
example : launchPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl

run_cmd do
  for (name,proof) in [(``launchArguments,``args),(``launchInitrd,``rd),
      (``launchTraversal,``Traversal.Library.derive)] do
    let some body := (← getConstInfo name).value? (allowOpaque := true)
      | throwError "Missing generated proof {name}"
    unless body.getUsedConstants.contains proof do throwError "{name} missed {proof}"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  unless ← Archive.permitted allowed ``launch do throwError "Unexpected launch dependencies"

end M0.QuerySuffix
