import Verification.M0
import Verification.M0.Regression.Board

/-! Two firmware-visible banks on the same board. A single extra
4 KiB page brings the exclusive physical end to 512 GiB. Both use
the same ELF, DTB placement, firmware reservation and selected hart. -/
namespace M0.Regression.DirectMap
open MachCSL M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private def board := machineAt 16 (512 * 1024)
regression_board board

def bank (full : Bool) : RamBank :=
  ⟨0x80000000, 2^39 - 0x80000000 - (if full then 0 else 4096)⟩

private def hw (full : Bool) : Family.Hardware :=
  ⟨bank full,10000000,fun _ => 13,fun i => i == 0⟩

private def target (full : Bool) := hardwareFile (hw full)

def input (full : Bool) : Input machine (target full) 0x100000000 0x200000 where
  resources := ⟨bank full,[13]⟩
  decoded := by
    rw [target,hardware_resources (hw full) (by cases full <;> decide +kernel)]
    kernel_rfl
  placement := by cases full <;> decide +kernel
  distinct := by change [13].Nodup; decide
  present := by simp; decide
  supported := by cases full <;> decide +kernel

def cpu (full : Bool) : Fin (input full).config.harts := ⟨0,by change 0 < 1; decide⟩

private def sel (full : Bool) : Selection machine (target full) 0x100000000 0x200000 13 :=
  ⟨input full,cpu full,rfl⟩

theorem limits : (input false).config.limit.toNat = 2^39 - 4096 ∧
    (input true).config.limit.toNat = 2^39 := by decide +kernel

private theorem geo (full : Bool) : Geometry.Suitable (input full).config := by
  cases full <;> decide +kernel

theorem covered (full : Bool) :
    let b := (input full).config
    Kspace.Table.Boot.active b ∧ Kspace.Table.Boot.Writable (Kspace.Refill.block b) ∧
      Kspace.Table.Boot.enough b = true := by
  cases full <;> decide +kernel

def endpoint (full : Bool) := if full then KA.mapPanic else KA.replaceEntry

theorem exit (full : Bool) : Input.kspacePC (input full).config = endpoint full := by
  cases full <;> decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem supervisor (full : Bool) :
    let i := input full
    let k := cpu full
    ∃ n, i.supervisorEntry k image GF
      { i.descriptorPoint k image n with pc := endpoint full }
      Input.logConfig (Binary.resumeAt (Input.metadataToken i.config (i.hart k))) := by
  exact KernelSafety.atPC (hardwareKernelSafety (GF := GF) (hw full)) (sel full)
    (by cases full <;> decide +kernel) (geo full) (exit full)

/-- The last page below the occupied-root boundary reaches the second request. -/
theorem second :
    let i := input false
    let k := cpu false
    ∃ n, i.kernelTo k image (directPoint (GF := GF) i k n) Input.logConfig (directResume i k) := by
  obtain ⟨active,writable,enough⟩ := covered false
  have small : (input false).config.limit.toNat < 2^39 := by rw [limits.1]; decide
  exact LogSafety.directKernel (hardwareLog (GF := GF) (hw false)) (sel false)
    (by decide +kernel) (geo false) ⟨active,writable,enough,small⟩

-- The reset stub's signed AUIPC cannot encode the placement at 4 GiB.
-- Use a smaller bank and the same hart to exercise the reset route.
private def stub := regression_stub 13 0x7e00
private def small : Family.Hardware := { hw false with ram := ⟨0x80000000,128 * 2^20⟩ }
private def start : Selection machine (hardwareFile small) stub.blob 0x200000 stub.hid.toNat where
  input := {
    resources := ⟨⟨0x80000000,128 * 2^20⟩,[13]⟩
    decoded := by rw [hardware_resources small (by decide +kernel)]; kernel_rfl
    placement := by decide +kernel
    distinct := by decide
    present := by simp; decide
    supported := by decide +kernel }
  index := ⟨0,by decide +kernel⟩
  selected := by kernel_rfl

theorem resetSecond :
    let i := start.input
    let k := start.index
    ∃ n, i.resetEntry k stub image (directPoint (GF := GF) i k n) Input.logConfig (directResume i k) :=
  LogSafety.directReset (hardwareLog (GF := GF) small) (a := stub) start
    (by constructor <;> decide +kernel) (by decide +kernel) (by decide +kernel)
    (by constructor <;> decide +kernel)

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``supervisor,``second,``resetSecond] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.Regression.DirectMap
