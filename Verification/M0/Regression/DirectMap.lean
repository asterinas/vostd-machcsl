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

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := (← Lean.collectAxioms ``supervisor).filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Direct-map boundary added dependencies {extra}"

end M0.Regression.DirectMap
