import Verification.M0.Artifact
import Verification.M0.Statuses
import Verification.M0.DirectMap

/-! The M0 artifact checks and both launch contracts for all valid
selections of enabled harts, including the parameterized memory bounds.
Additional regressions are opt-in. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable [Board] [BootWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Apply the supervisor contract to the checked input. No particular
firmware, machine-mode reset address or SBI implementation is selected. -/
theorem checkedKernelSafety : KernelSafety (GF := GF) dt :=
  kernelSafety checkedFile

/-- A shared continuation for all supported placements of this file family. -/
theorem hardwareLog (hw : Hardware) (xs : List (Payloads.Update dt) := []) :
    LogSafety (GF := GF) (hardwareFile hw xs) :=
  logsFor uniform (uniform.patched (cpuTable.compatible hw uniform cpuTable_valid) xs)

theorem hardwareKernelSafety (hw : Hardware) (xs : List (Payloads.Update dt) := []) :
    KernelSafety (GF := GF) (hardwareFile hw xs) :=
  (hardwareLog hw xs).kernel

theorem selectedLog (on : Nat → Bool) : LogSafety (GF := GF) (selectedFile on) :=
  hardwareLog (selection on)

theorem checkedLog : LogSafety (GF := GF) dt := checkedFile.log

omit [BootWindow] in
/-- A separate corollary for the test firmware, including its 23 machine instructions. -/
theorem checkedResetSafety [Reset.StubWindow] : ResetSafety (GF := GF) dt :=
  resetKernelSafety checkedFile

open M0.Artifact (image)

omit [BootWindow] in

/-- Instantiate the conditional result at exactly the address and ID
chosen by the planner, including the firmware encoding in reset mode. -/
theorem LogSafety.atChoice [Reset.StubWindow] {tree : File} (log : LogSafety (GF := GF) tree)
    {r : Resources} {fw : Nat} {wanted : Option Nat} {resetMode : Bool} {s : DtbPlacement.Handoff}
    (read : Runtime.discover tree = some r) (host : r.Covered machine)
    (chosen : DtbPlacement.choose r.required image tree r fw wanted resetMode = some s) :
    DtbPlacement.acceptsId wanted s.hid ∧
    (∃ t : Selection machine tree s.pa fw s.hid,
      t.input.reachesInfo (GF := GF) t.index image (t.input.supervisorTo t.index image)
        (t.input.descriptorSupervisor (GF := GF) t.index image)) ∧
    (resetMode = true → s.firmware.hid.toNat = s.hid ∧ s.firmware.blob = s.pa ∧
      ∃ t : Selection machine tree s.firmware.blob fw s.firmware.hid.toNat,
        t.input.reachesInfo (GF := GF) t.index image (t.input.bootTo t.index s.firmware image)
          (t.input.descriptorReset (GF := GF) t.index image s.firmware)) := by
  obtain ⟨ok,accepted,small,low,_⟩ := DtbPlacement.choose_ok read chosen
  have launch := (Resources.launch_on read).mpr ⟨host,ok⟩
  refine ⟨accepted,log.supervisor launch,?_⟩
  intro mode
  obtain ⟨start,id,addr⟩ := DtbPlacement.encode launch (small mode) (low mode)
  exact ⟨id,addr,log.reset start⟩

instance (b : BootConfig) : Decidable (DirectReady b) :=
  decidable_of_iff (Kspace.Table.Boot.active b ∧
    Kspace.Table.Boot.Writable (Kspace.Refill.block b) ∧ Kspace.Table.Boot.enough b = true ∧
    b.limit.toNat < 2^39) ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.active,h.writable,h.enough,h.small⟩⟩

omit [BootWindow] in
/-- The reporting tool tests the configuration built from the decoded resources.
The chosen placement produces the very same configuration on both routes. -/
theorem LogSafety.directAtChoice [Reset.StubWindow] {tree : File} (log : LogSafety (GF := GF) tree)
    {r : Resources} {fw : Nat} {wanted : Option Nat} {resetMode : Bool} {s : DtbPlacement.Handoff}
    (read : Runtime.discover tree = some r) (host : r.Covered machine)
    (chosen : DtbPlacement.choose r.required image tree r fw wanted resetMode = some s)
    (ready : DirectReady (r.config tree s.pa fw)) :
    (∃ (t : Selection machine tree s.pa fw s.hid) (n : Nat),
      t.input.kernelTo t.index image (directPoint (GF := GF) t.input t.index n)
        Input.logConfig (directResume t.input t.index)) ∧
    (resetMode = true →
      ∃ (t : Selection machine tree s.firmware.blob fw s.firmware.hid.toNat) (n : Nat),
        t.input.resetEntry t.index s.firmware image (directPoint (GF := GF) t.input t.index n)
          Input.logConfig (directResume t.input t.index)) := by
  obtain ⟨ok,_,small,low,_⟩ := DtbPlacement.choose_ok read chosen
  have launch := (Resources.launch_on read).mpr ⟨host,ok⟩
  have same {pa : PAddr} (i : Input machine tree pa fw) (eq : pa = s.pa) :
      DirectReady i.config := by
    unfold Input.config
    rw [Option.some.inj (i.decoded.symm.trans read),eq]
    exact ready
  constructor
  · obtain ⟨t,elf,_,geo⟩ := launch
    exact ⟨t,log.directKernel t elf geo (same t.input rfl)⟩
  intro mode
  obtain ⟨⟨t,args,elf,geo⟩,_,addr⟩ := DtbPlacement.encode launch (small mode) (low mode)
  exact ⟨t,log.directReset t args elf geo (same t.input addr)⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``checkedKernelSafety,``hardwareKernelSafety,``checkedResetSafety,
      ``hardwareLog,``selectedLog,``checkedLog,``LogSafety.atChoice,``LogSafety.directAtChoice] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
