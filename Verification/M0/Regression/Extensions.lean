import Verification.M0.Inspection
import Verification.M0.Rebuild
import Verification.M0.Fixtures
import M0.Certificates.Family.Choices.Launch

/-! The second CPU lists zbb before zba. Recheck the changed probe,
then transfer the result to other RAM banks and CPU selections. -/
namespace M0.ExtensionChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image code)

set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

def moved : File := Edit.put (Edit.put dt2 1264 98) 1268 97

example : Fdt.cstr moved 1168 121 = some
    (Fdt.ascii ("rv64imafdch_zicbom_zicboz_zicntr_zicsr_zifencei_zihintntl_zihintpause_zihpm_zawrs_" ++
     "zfa_zca_zcd_zbb_zba_zbc_zbs_sstc_svadu")) := by kernel_rfl
example : Raw.compatible dt2 moved = false := by kernel_rfl
example : Feature.Canonical.accepts image moved (Feature.Canonical.offsets moved) = false := by kernel_rfl

inspect_boot moved as checked

theorem profile : Uniform image moved :=
  .of_ready checked (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide +kernel)

theorem file {target : File} (ok : Raw.compatible moved target = true) : BootFile target :=
  BootFile.of_profile profile ok

example : BootFile (withBank moved ⟨0x80000000,2^40⟩) := file (by kernel_rfl)

def selections : Selections checked.certificate moved :=
  (checked.selections? (Agreement.refl _ _)).get (by kernel_rfl)

private def table : CpuTable moved := (CpuTable.read moved).get (by kernel_rfl)
private theorem valid : table.Valid := by decide +kernel

theorem exactly (other : File) :
    Raw.compatible moved other = true ↔
      ∃ hw : Hardware, hw.encodable (Fdt.memoryWidths moved) ∧
        ∃ xs : List (Payloads.Update moved), SameBytes (table.patched hw xs) other :=
  table.compatible_iff_generated profile valid (by decide +kernel)

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem boot (on : Nat → Bool)
    (ok : deviceFits machine image (selections.layout.file on) pa fw hid
      (selections.layout.harts on) = true) :
    SupervisorSafety (GF := GF) image (selections.layout.file on) pa fw hid :=
  selections.supervisor on code.onBoard ok

theorem reset (on : Nat → Bool)
    (ok : stubFits machine image (selections.layout.file on) fw a
      (selections.layout.harts on) = true) :
    ResetSafety (GF := GF) image (selections.layout.file on) fw a :=
  selections.reset on code.onBoard ok

/-- The same alternate probe proof handles any new IDs, clock,
nonempty subset at launch, RAM bank and protected edits. -/
theorem reconfigured (hw : Hardware) (fits : hw.encodable (Fdt.memoryWidths moved))
    (xs : List (Payloads.Update moved))
    (wanted reserve : Option Nat) :
    Result (GF := GF) (table.patched hw xs) wanted reserve
      (some (planFor moved (hw.resources table.rows.length) wanted reserve)) :=
  hardware_result table profile valid (by kernel_rfl) hw fits xs

-- Replacing zfa with zfb changes the intersection. Exercise the
-- proposal failure separately from the kernel-checked positive proofs.
run_cmd do
  if let .ok _ := Feature.proposePlan image (Edit.put dt2 1252 98) then
    throwError "unexpected plan for changed extension masks"

run_cmd do
  for name in [``boot,``reset,``exactly,``reconfigured] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.ExtensionChecks
