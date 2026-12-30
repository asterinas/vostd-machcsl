import Verification.M0.Regression.ISAArchive
import Verification.M0.Regression.BoundedLaunch

/-! Restore /chosen and change all three CPU ISA strings. Take the ISA,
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
example : Runtime.discover source = some ⟨⟨0x80000000,0x08000000⟩,[4,3,0]⟩ := by kernel_rfl
example : ((afterBindings source).map Hole.start == (afterBindings tree).map Hole.start) = true :=
  by kernel_rfl
example : Observed.sameLayout tree changed = false := by kernel_rfl
example : accepts source tree slots = false := by kernel_rfl
example : accepts source tree (suggested source).tail = false := by kernel_rfl
example : accepts source (Edit.write tree 36 4 96) (suggested source) = false := by kernel_rfl
example : (cache.derive image tree 2).isSome = false := by kernel_rfl

def migrated : Family.Traversal image tree (FromFile.harts tree) :=
  (cache.derive image tree (FromFile.harts tree)).get (by kernel_rfl)

open M0.BoundedLaunch in
theorem file : BootFile tree :=
  BootFile.of_searches (migrated.certificate launchArguments
    ⟨by decide +kernel,launchReservations,launchInitrd⟩ (by kernel_rfl)
    (Feature.Mixed.Selected.evidence launchValid))

open M0.BoundedLaunch in
run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``file,``Traversal.derive,``Cache.derive,``Cache.retarget,``migrated,``cache] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"
  let some body := (← getConstInfo ``migrated).value? (allowOpaque := true)
    | throwError "Missing traversal proof"
  unless body.getUsedConstants.contains ``cache do
    throwError "Expected the stronger source guard"
  let some proof := (← getConstInfo ``file).value? (allowOpaque := true)
    | throwError "Missing file proof"
  for dep in [``migrated,``launchArguments,``launchReservations,``launchInitrd,``launchValid] do
    unless proof.getUsedConstants.contains dep do throwError "Missing target evidence {dep}"

end M0.ISAFields
