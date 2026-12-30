import M0.Certificates.Family.Traversal.Fields.Link
import Verification.M0.Regression.ISAFields
import Verification.M0.Regression.BoundedLaunch

/-! Reuse the masked source for the three-CPU target. Take the ISA,
reservations, initrd and argument evidence from the target, independently
of the traversal that supplied its earlier launch result. -/
namespace M0.ISAFields
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)
open M0.Reordered (tree)
open Traversal.Fields

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

example : slots.length = 3 := by kernel_rfl
example : slots.all (fun h => source.byte (h.start+8) != tree.byte (h.start+8)) = true := by kernel_rfl
example : Observed.sameLayout source tree = false := by kernel_rfl
example : accepts source tree slots.tail = false := by kernel_rfl
example : accepts source (Edit.write tree 36 4 96) slots = false := by kernel_rfl

def migrated : Family.Traversal image tree (FromFile.harts tree) :=
  (cache.derive image tree (FromFile.harts tree)).get (by kernel_rfl)

open M0.BoundedLaunch in
theorem file : BootFile tree :=
  BootFile.of_searches (migrated.certificate launchArguments
    ⟨by decide +kernel,launchReservations,launchInitrd⟩ (by kernel_rfl)
    (Feature.Mixed.Selected.evidence launchValid))

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``file,``Cache.derive,``Cache.retarget,``migrated,``cache] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  let some body := (← getConstInfo ``migrated).value? (allowOpaque := true)
    | throwError "Missing traversal proof"
  unless body.getUsedConstants.contains ``cache do
    throwError "Expected the stronger source guard"

end M0.ISAFields
