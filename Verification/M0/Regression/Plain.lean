import Verification.M0.Derive
import Verification.M0.Rebuild
import Verification.M0.Fixtures

/-! Remove the two-CPU topology without adding padding and disable both
slots. Check a representative with only the first CPU enabled. The final
enabled and disabled branches have different temporary registers.
One checked plan must cover every nonempty subset of the two slots. -/
namespace M0.PlainCPUs
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "two_plain_cpus%" : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let data := MachCSL.Binary.File.pack (raw.extract 0 1424 ++ raw.extract 1524 raw.size)
  let p := Edit.write (Edit.write (Edit.write data 4 4 data.size)
    12 4 (Fdt.word dt2 12 - 100)) 36 4 (Fdt.word dt2 36 - 100)
  let tree := Feature.paint (Feature.paint p 696 false) 1096 false
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr tree.size) (toExpr tree.chunks)

def target : File := two_plain_cpus%

example : Runtime.discover target = some ⟨⟨0x80000000,64 * 2^20⟩,[]⟩ := by kernel_rfl
example : (FromFile.route target).children.items.length = 2 := by kernel_rfl
example : Pattern.Discovery.fits image target = false := by kernel_rfl

verify_source target as verified, profile

example : (propose target).map (fun p => (p.supervisor,p.reset)) = some (none,none) := by kernel_rfl

def table : CpuTable target := (CpuTable.read target).get (by kernel_rfl)
theorem valid : table.Valid := by decide +kernel

def exampleBoard (on : Nat → Bool) : Hardware :=
  ⟨⟨0x80000000,2^40⟩,12500000,fun i => if i == 0 then 4095 else 13,on⟩

example : Runtime.discover (table.file (exampleBoard (· == 1))) =
    some ⟨⟨0x80000000,2^40⟩,[13]⟩ := by kernel_rfl

example : (propose (table.file (exampleBoard (fun _ => false)))).map
    (fun p => (p.resources.ids,p.supervisor,p.reset)) = some ([],none,none) := by kernel_rfl

theorem selections [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (hw : Hardware) (fits : hw.encodable) (xs : List (Payloads.Update target))
    (wanted reserve : Option Nat) :
    Result (GF := GF) (table.patched hw xs) wanted reserve
      (some (planFor target (hw.resources table.rows.length) wanted reserve)) :=
  hardware_result table profile valid (by kernel_rfl) hw fits xs

run_cmd do
  let deps ← Lean.collectAxioms ``selections
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "CPU selection proof added dependencies {extra}"

end M0.PlainCPUs
