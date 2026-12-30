import M0.Certificates.Family.Traversal.Fields.Bounds
import Verification.M0.Regression.ISAArchive

/-! Replace NOPs after the resource nodes with two root children,
nested devices and new property records. The new property payloads
are covered by the source suffix, without an old slot for each one.
Changing the first device type exercises the target CPU checks. -/
namespace M0.StructureSuffix
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.Regression
open M0.Artifact (image)
open Traversal.Fields

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def devices :=
  nodeBytes "soc" (nodeBytes "bridge@0" (nodeBytes "serial@0" (zeroField 7 0)) ++
    nodeBytes "interrupt-controller@1000" (zeroField 16 0)) ++
  nodeBytes "peripheral@2000" (zeroField 4 0)

def insert (dt : File) (extra : ByteArray) : Option File := do
  let tail ← afterBindings dt
  let bytes := rawBytes dt
  let f := Binary.File.pack (bytes.extract 0 tail.start ++ extra ++ bytes.extract tail.start dt.size)
  return Edit.write (Edit.write (Edit.write f 4 4 f.size)
    12 4 (Fdt.word dt 12 + extra.size)) 36 4 (Fdt.word dt 36 + extra.size)

private def firstType (dt : File) : Option Hole := do
  let t ← Fdt.parse dt
  let cpu ← t.children.find? (·.named "cpu")
  let p ← cpu.get "device_type"
  return ⟨p.off,p.len⟩

elab "extra_devices% " flag:num : term => do
  let data := if flag.getNat == 0 then
    (List.range (devices.size / 4)).foldl (fun a _ => a ++ word 4) ByteArray.empty
    else devices
  let some dt := insert M0.Reordered.tree data | throwError "Missing resource nodes"
  if flag.getNat == 0 then return fileExpr dt
  let some kind := firstType dt | throwError "Missing CPU device type"
  return fileExpr (Edit.put dt kind.start (if flag.getNat == 1 then 118 else 255))

def template : File := extra_devices% 0
def target : File := extra_devices% 1
def malformed : File := extra_devices% 2

def tail := (afterBindings template).get (by kernel_rfl)
def protectedFields := [tail,(firstType template).get (by kernel_rfl)]
check_guarded_traversal template hiding protectedFields as cache

example : afterBindings target = some tail := by kernel_rfl
example : (Payloads.fields target).length = (Payloads.fields template).length + 3 := by kernel_rfl
example : accepts template target protectedFields.tail = false := by kernel_rfl
example : accepts template (Edit.put target (tail.start - 1) 0) protectedFields = false := by kernel_rfl
example : Runtime.discover template = some ⟨⟨0x80000000,0x08000000⟩,[4,3,0]⟩ := by kernel_rfl
example : Runtime.discover target = some ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩ := by kernel_rfl
example : (cache.derive image target 3).isSome = false := by kernel_rfl

-- The invalid text is inside the guard. Byte agreement alone must
-- not let the dispatcher accept the old CPU classifications.
example : accepts template malformed protectedFields = true := by kernel_rfl
example : (cache.derive image malformed (FromFile.harts malformed)).isSome = false := by kernel_rfl

run_cmd do
  let some hit ← Archive.find (mkCIdent ``target) target
    | throwError "Expected a guarded traversal for the changed device type"
  unless hit.proof == ``cache do throwError "Unexpected proof {hit.proof}"
  if let some miss ← Archive.find (mkCIdent ``malformed) malformed then
    throwError "Unexpected proof {miss.proof} for invalid device text"

private theorem hit : (cache.derive image target (FromFile.harts target)).isSome = true :=
  by kernel_rfl

def migrated := (cache.derive image target (FromFile.harts target)).get hit

theorem bounds : Bounds cache migrated := cache.bounds (Option.some_get hit).symm

theorem suffix :
    ∃ h, Fdt.header template = some h ∧ Fdt.header target = some h ∧
      tail.start < h.stop ∧ tail.start + tail.size = h.stop :=
  bounds.suffix (by kernel_rfl)

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``cache,``migrated,``bounds,``suffix] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.StructureSuffix
