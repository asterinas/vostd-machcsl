import Verification.M0.Regression.ISAString
import Verification.M0.External
import Verification.M0.Regression.Bytes

/-! An enabled CPU with padded status, MMU and device fields, and
an inactive CPU whose status contains only NUL bytes. -/
namespace M0.PropertyTextChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "padded_cpu%" : term => do
  let some tree := Fdt.parse dt2 | throwError "No fixture"
  let a :: b :: _ := tree.children.filter (·.named "cpu") | throwError "Missing CPUs"
  let some s := a.get "status" | throwError "No status"
  let some t := b.get "status" | throwError "No second status"
  let some m := a.get "mmu-type" | throwError "No MMU type"
  let some ty := a.get "device_type" | throwError "No device type"
  let first := Edit.write dt2 s.off 5 0x6f6b000000
  let second := Edit.write first t.off 5 0
  let mmu := Edit.put (Edit.write second (m.off-8) 4 12) (m.off+11) 0
  let raw := rawBytes (Edit.write mmu (ty.off-8) 4 8)
  let bytes := raw.extract 0 (ty.off+4) ++ word 0 ++ raw.extract (ty.off+4) raw.size
  let dt := MachCSL.Binary.File.pack bytes
  return fileExpr (Edit.write (Edit.write (Edit.write dt 4 4 dt.size)
    12 4 (Fdt.word dt2 12 + 4)) 36 4 (Fdt.word dt2 36 + 4))

def padded : File := padded_cpu%

example : (Fdt.parse padded).map (fun t => (t.children.filter (·.named "cpu")).map fun n =>
    (Fdt.stringProp padded n "status",Fdt.stringProp padded n "mmu-type",
      Fdt.stringProp padded n "device_type")) =
  some [(some (Fdt.ascii "ok"),some (Fdt.ascii "riscv,sv57"),some (Fdt.ascii "cpu")),
    (some [],some (Fdt.ascii "riscv,sv57"),some (Fdt.ascii "cpu"))] := by kernel_rfl

example : Runtime.discover padded = some ⟨⟨0x80000000,2^26⟩,[0]⟩ := by kernel_rfl
example : (status? image padded 580,status? image padded 984) = (some true,some false) := by
  kernel_rfl

-- A NUL inside the string is different from trailing padding. The
-- first two bytes alone must not be taken as an enabled status.
def embeddedNul := Edit.put padded 703 120
example : Fdt.cstr embeddedNul 700 5 = some (Fdt.ascii "ok") := by kernel_rfl
example : status? image embeddedNul 580 = some false := by kernel_rfl
example : Runtime.discover embeddedNul = some ⟨⟨0x80000000,2^26⟩,[]⟩ := by kernel_rfl

check_isa_properties padded as selectedFileISA, selectedFileValid

theorem isa : FeatureProof image padded (Classical.choose selectedFileValid) selectedFileISA.masks :=
  Classical.choose_spec selectedFileValid

example : (propose padded).any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl
-- The padded layout needs a fresh structural /cpus return. Only the
-- enabled hart reaches its ISA property.
example : selectedFileISA.direct = 1 ∧ selectedFileISA.book = [] ∧
    selectedFileISA.masks = Feature.Masks.reference :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

run_cmd M0.Regression.audit [``isa]

end M0.PropertyTextChecks
