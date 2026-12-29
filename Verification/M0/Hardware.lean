import Verification.M0.Universal
import Verification.M0.Rebuild

/-! A hardware-level interface to the selected ELF and DTB. Slot
numbers are zero-based and include disabled CPUs. All byte positions
come from the checked template. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def cpuTable : CpuTable dt := (CpuTable.read dt).get (by kernel_rfl)
theorem cpuTable_valid : cpuTable.Valid := by decide +kernel
theorem protectedPayloads : Payloads.protects dt = true := by kernel_rfl

def hardwareFile (hw : Hardware) (xs : List (Payloads.Update dt) := []) :=
  cpuTable.patched hw xs

theorem payloadBounds : Payloads.Copyable dt := by decide +kernel
theorem reportClear : cpuTable.reportClear := by decide +kernel

/-- Every supported file can be recovered as a hardware assignment
plus device data. No external proof of its construction is needed. -/
theorem hardware_iff (target : File) :
    SupportedDTB target ↔ ∃ hw : Hardware, hw.encodable (Fdt.memoryWidths dt) ∧
      ∃ xs : List (Payloads.Update dt), SameBytes (hardwareFile hw xs) target := by
  rw [SupportedDTB,Runtime.SupportedDTB,List.any_cons,List.any_nil,Bool.or_false]
  exact cpuTable.compatible_iff_generated uniform cpuTable_valid payloadBounds

theorem hardware_readback (hw : Hardware) (fits : hw.encodable (Fdt.memoryWidths dt))
    (xs : List (Payloads.Update dt)) :
    observations (hardwareFile hw xs) = some (hw.report cpuTable.rows.length).fields :=
  (cpuTable.readback uniform cpuTable_valid reportClear hw fits xs).2

theorem hardware_resources (hw : Hardware) (fits : hw.encodable (Fdt.memoryWidths dt))
    (xs : List (Payloads.Update dt)) :
    Runtime.discover (hardwareFile hw xs) = some (hw.resources cpuTable.rows.length) :=
  cpuTable.decode_patched hw uniform cpuTable_valid protectedPayloads fits xs

theorem hardware_clock (hw : Hardware) :
    ((Fdt.parse (hardwareFile hw)).bind fun tr => Fdt.cell (hardwareFile hw) tr.cpus
      "timebase-frequency") = some hw.timebase.toNat :=
  cpuTable.timebase hw uniform cpuTable_valid

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Both execution theorems and the failure cases hold for the
original bytes and every re-encoding of the same hardware. -/
theorem m0_rebuild (target : File) (accepted : cpuTable.accepts target = true)
    (xs : List (Payloads.Update dt)) (wanted reserve : Option Nat) :
    let hw := cpuTable.recover target
    let answer := some (planFor dt (hw.resources cpuTable.rows.length) wanted reserve)
    Result (GF := GF) target wanted reserve answer ∧
    Result (GF := GF) (hardwareFile hw xs) wanted reserve answer :=
  rebuild_results cpuTable uniform cpuTable_valid reportClear accepted xs

theorem m0_hardware_safe (hw : Hardware) (pa : PAddr) (fw hid : Nat)
    (short : (Fdt.memoryWidths dt).size = .one → hw.ram.size < 2^32)
    (fits : (hw.resources cpuTable.rows.length).Fits machine image dt pa fw hid)
    (xs : List (Payloads.Update dt) := []) :
    SupervisorSafety (GF := GF) image (hardwareFile hw xs) pa fw hid :=
  cpuTable.supervisor hw code.onBoard uniform cpuTable_valid protectedPayloads short fits xs

theorem m0_hardware_reset_safe (hw : Hardware) (fw : Nat) (a : Reset.Args)
    (short : (Fdt.memoryWidths dt).size = .one → hw.ram.size < 2^32)
    (fits : (hw.resources cpuTable.rows.length).Fits machine image dt a.blob fw a.hid.toNat)
    (xs : List (Payloads.Update dt) := []) :
    ResetSafety (GF := GF) image (hardwareFile hw xs) fw a :=
  cpuTable.reset hw code.onBoard uniform cpuTable_valid protectedPayloads short fits xs

/-- An existing file may come from firmware, with no proof of how it
was constructed. These two checks use only the source field table. -/
theorem m0_external_safe (target : File) (pa : PAddr) (fw hid : Nat)
    (checked : cpuTable.acceptsBoot machine image target pa fw hid = true) :
    SupervisorSafety (GF := GF) image target pa fw hid := by
  obtain ⟨compatible,fit⟩ := (cpuTable.boot_iff uniform cpuTable_valid).mp checked
  exact m0_boot_safe _ _ _ _ (List.any_eq_true.mpr ⟨dt,.head _,compatible⟩) fit

theorem m0_external_reset_safe (target : File) (fw : Nat) (a : Reset.Args)
    (checked : cpuTable.acceptsReset machine image target fw a = true) :
    ResetSafety (GF := GF) image target fw a := by
  obtain ⟨compatible,fit⟩ := (cpuTable.reset_iff uniform cpuTable_valid).mp checked
  exact m0_reset_safe _ _ _ (List.any_eq_true.mpr ⟨dt,.head _,compatible⟩) fit

theorem m0_memory_safe (hw : Hardware) (fw hid : Nat)
    (short : (Fdt.memoryWidths dt).size = .one → hw.ram.size < 2^32)
    (usable : Usable machine (hw.resources cpuTable.rows.length) fw hid)
    (len : dt.size + 4096 ≤ windowBytes)
    (xs : List (Payloads.Update dt) := []) :
    SupervisorSafety (GF := GF) image (hardwareFile hw xs)
      (windowStart hw.ram windowBytes) fw hid :=
  m0_hardware_safe hw _ fw hid short
    (usable.fits (.table uniform cpuTable_valid (cpuTable.count_le hw)) len) xs

theorem m0_memory_reset_safe (hw : Hardware) (fw : Nat) (a : Reset.Args)
    (short : (Fdt.memoryWidths dt).size = .one → hw.ram.size < 2^32)
    (usable : Usable machine (hw.resources cpuTable.rows.length) fw a.hid.toNat)
    (len : dt.size + 4096 ≤ windowBytes)
    (loc : InWindow hw.ram dt.size windowBytes a.blob)
    (xs : List (Payloads.Update dt) := []) :
    ResetSafety (GF := GF) image (hardwareFile hw xs) fw a :=
  m0_hardware_reset_safe hw fw a short
    (usable.at_address (.table uniform cpuTable_valid (cpuTable.count_le hw)) len loc) xs

theorem m0_external_memory_safe (target : File) (pa : PAddr) (fw hid : Nat)
    (agree : cpuTable.accepts target = true)
    (usable : Usable machine (cpuTable.extract target) fw hid)
    (len : dt.size + 4096 ≤ windowBytes)
    (loc : InWindow (cpuTable.extract target).ram dt.size windowBytes pa) :
    SupervisorSafety (GF := GF) image target pa fw hid := by
  apply m0_external_safe
  exact Bool.and_eq_true_iff.mpr ⟨agree,decide_eq_true
    (usable.at_address (.table uniform cpuTable_valid cpuTable.extract_count_le) len loc)⟩

/-- Pick both variable instruction words from the selected resources.
The stub uses a low DTB address, including on boards with high RAM. -/
theorem m0_reset_for_hart (hw : Hardware) (fw hid : Nat)
    (short : (Fdt.memoryWidths dt).size = .one → hw.ram.size < 2^32)
    (usable : Usable machine (hw.resources cpuTable.rows.length) fw hid)
    (len : dt.size + 4096 ≤ windowBytes) (small : hid < 2^11)
    (xs : List (Payloads.Update dt) := []) :
    ResetSafety (GF := GF) image (hardwareFile hw xs) fw (firmwareFor hw.ram hid) :=
  m0_hardware_reset_safe hw fw (firmwareFor hw.ram hid) short
    (usable.reset (.table uniform cpuTable_valid (cpuTable.count_le hw)) len small) xs

theorem m0_external_memory_reset_safe (target : File) (fw hid : Nat)
    (agree : cpuTable.accepts target = true)
    (usable : Usable machine (cpuTable.extract target) fw hid)
    (len : dt.size + 4096 ≤ windowBytes) (small : hid < 2^11) :
    ResetSafety (GF := GF) image target fw (firmwareFor (cpuTable.extract target).ram hid) := by
  apply m0_external_reset_safe
  exact Bool.and_eq_true_iff.mpr ⟨agree,decide_eq_true
    (usable.reset (.table uniform cpuTable_valid cpuTable.extract_count_le) len small)⟩

run_cmd do
  for (name,basis) in [(``hardware_iff,``Runtime.fromCertifiedDevice),
                       (``hardware_readback,``Runtime.fromCertifiedDevice),
                       (``m0_rebuild,``Runtime.fromCertifiedStub),
                       (``numbered_boot,``Runtime.fromCertifiedDevice),
                       (``numbered_reset,``Runtime.fromCertifiedStub),
                       (``m0_reset_for_hart,``Runtime.fromCertifiedStub),
                       (``m0_external_memory_reset_safe,``Runtime.fromCertifiedStub),
                       (``m0_memory_safe,``Runtime.fromCertifiedDevice),
                       (``m0_memory_reset_safe,``Runtime.fromCertifiedStub),
                       (``m0_external_memory_safe,``Runtime.fromCertifiedDevice),
                       (``m0_hardware_safe,``Runtime.fromCertifiedDevice),
                       (``m0_hardware_reset_safe,``Runtime.fromCertifiedStub),
                       (``m0_external_safe,``Runtime.fromCertifiedDevice),
                       (``m0_external_reset_safe,``Runtime.fromCertifiedStub)] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms basis
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
  Lean.logInfo "Checked hardware and external file contracts for reset and supervisor launches"

end M0.FileChecks
