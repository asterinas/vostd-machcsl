import Verification.M0.Hardware

/-! Recover the memory bank, clock and IDs from the source and change
only the enabled set. The argument is indexed by CPU ordinal, just
like the hardware interface. No particular ISA plan is required. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image code)
open Family.FromFile

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def selection (on : Nat → Bool) : Family.Hardware :=
  { cpuTable.recover dt with enabled := on }

def selectedFile (on : Nat → Bool) := hardwareFile (selection on)

def selectedResources (on : Nat → Bool) := (selection on).resources cpuTable.rows.length

theorem discovered (on : Nat → Bool) :
    Runtime.discover (selectedFile on) = some (selectedResources on) :=
  hardware_resources (selection on) (cpuTable.recover_encodable dt) []

theorem selectedHarts (on : Nat → Bool) :
    harts (selectedFile on) = ((List.range cpuTable.rows.length).filter on).length := by
  rw [harts_eq (discovered on)]
  exact List.length_map _

def enabledCount (on : Nat → Bool) := ((List.range cpuTable.rows.length).filter on).length

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

variable (on : Nat → Bool)

theorem supervisorFor
    (fits : deviceFits machine image (selectedFile on) pa fw hid (enabledCount on) = true) :
    SupervisorSafety (GF := GF) image (selectedFile on) pa fw hid := by
  have accepted : Family.Raw.compatible dt (selectedFile on) = true :=
    uniform.patched (cpuTable.compatible (selection on) uniform cpuTable_valid) []
  apply (BootFile.of_profile uniform accepted).supervisor
  rw [LaunchConditions.iff,selectedHarts on]
  exact fits

theorem resetFor
    (fits : stubFits machine image (selectedFile on) fw a (enabledCount on) = true) :
    ResetSafety (GF := GF) image (selectedFile on) fw a := by
  have accepted : Family.Raw.compatible dt (selectedFile on) = true :=
    uniform.patched (cpuTable.compatible (selection on) uniform cpuTable_valid) []
  apply (BootFile.of_profile uniform accepted).reset
  rw [ResetConditions.iff,selectedHarts on]
  exact fits

end

run_cmd do
  for (name,basis) in [(``supervisor,``Runtime.fromCertifiedDevice),
                       (``reset,``Runtime.fromCertifiedStub),
                       (``BootFile.memory,``Runtime.fromCertifiedDevice),
                       (``BootFile.memory_reset,``Runtime.fromCertifiedStub),
                       (``BootFile.at_handoff,``Runtime.fromCertifiedDevice),
                       (``BootFile.at_reset,``Runtime.fromCertifiedStub),
                       (``BootFile.at_minimum,``Runtime.fromCertifiedDevice),
                       (``BootFile.reset_at_minimum,``Runtime.fromCertifiedStub),
                       (``hardware_bank,``Runtime.fromCertifiedStub),
                       (``planned,``Runtime.fromCertifiedStub),
                       (``numbered_boot,``Runtime.fromCertifiedDevice),
                       (``numbered_reset,``Runtime.fromCertifiedStub),
                       (``supervisorFor,``Runtime.fromCertifiedDevice),
                       (``resetFor,``Runtime.fromCertifiedStub),
                       (``boot_of_layout,``Runtime.fromCertifiedDevice),
                       (``reset_of_layout,``Runtime.fromCertifiedStub),
                       (``m0_boot_safe,``Runtime.fromCertifiedDevice),
                       (``m0_reset_safe,``Runtime.fromCertifiedStub)] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms basis
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
  logInfo m!"Checked reset and supervisor paths to fmt::write for all valid selections (enabled in file = {harts dt}, CPU slots = {cpuTable.rows.length})"

end M0.FileChecks
