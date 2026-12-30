import Verification.M0.Automatic
import Verification.M0.Regression.BoundedLaunch

/-! An explicitly disabled CPU has a nine-byte status value. A selected
input with no enabled ID needs no editable status or artificial representative. -/
namespace M0.DisabledTarget
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks M0.Regression

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "disabled_tree%" : term => do
  let some t := Fdt.parse dt1 | throwError "expected the one-hart fixture"
  let some cpu := t.children.head? | throwError "missing CPU"
  let some prop := cpu.get "status" | throwError "missing status"
  let raw := rawBytes dt1
  let payload := "disabled".toUTF8.push 0
  let pad := ByteArray.mk (Array.replicate (Fdt.align4 payload.size-payload.size) 0)
  let bytes := raw.extract 0 (prop.off-8) ++ word payload.size ++
    raw.extract (prop.off-4) prop.off ++ payload ++ pad ++
    raw.extract (prop.off + Fdt.align4 prop.len) raw.size
  let file := Binary.File.pack bytes
  return fileExpr (Edit.write (Edit.write (Edit.write file 4 4 file.size)
    12 4 (Fdt.word dt1 12 + file.size - dt1.size)) 36 4 (Fdt.word dt1 36 + file.size - dt1.size))

def tree : File := disabled_tree%
verify_input tree as inactive

example : inactivePlan.map (fun p => (p.resources.ids,p.supervisor,p.reset)) =
    some ([],none,none) := by kernel_rfl

run_cmd do
  let some body := (← getConstInfo ``inactiveFile).value? (allowOpaque := true)
    | throwError "Missing target proof"
  unless body.getUsedConstants.contains ``BootFile.of_no_harts do
    throwError "Expected the proof of empty selection"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := (← Lean.collectAxioms ``inactive).filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Additional axioms {extra}"

end M0.DisabledTarget

/-! The changed input reuses the earlier selected certificate without
naming its declaration or rechecking an ISA path. -/
namespace M0.AutomaticTarget
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.Regression
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "auto_target%" : term => do
  let some f := withId Reordered.tree 0 7 | throwError "missing first CPU"
  return fileExpr (withBank f ⟨0x80000000,2^28⟩)

def edited : File := auto_target%

verify_input edited as reused

example : reusedPlan.map (·.resources) = some ⟨⟨0x80000000,2^28⟩,[7,3,0]⟩ := by kernel_rfl

run_cmd do
  let some proof := (← getConstInfo ``reusedFile).value? (allowOpaque := true)
    | throwError "Missing target proof"
  unless proof.getUsedConstants.contains ``reusedObserved do
    throwError "The selected input should reuse the earlier path"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := (← Lean.collectAxioms ``reused).filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Additional axioms {extra}"

end M0.AutomaticTarget
