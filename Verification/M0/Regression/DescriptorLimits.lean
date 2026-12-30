import Verification.M0
import Verification.M0.Regression.Board

/-! Reach both descriptor limits from supervisor entry with the linked
image and the one-hart DTB. Only the memory tuple and placement vary. -/
namespace M0.Regression.DescriptorLimits
open MachCSL M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)
open Metadata

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private def board := machineAt 1 (2048 * 1024)
regression_board board

inductive Limit where
  | exhausted
  | outside

private def bank : Limit → RamBank
  | .exhausted => ⟨0x801ff000,152 * 4096⟩
  | .outside => ⟨0x80000000,2048 * 2^30⟩

private def pa : Limit → PAddr
  | .exhausted => BitVec.ofNat 64 ((bank .exhausted).limit - 3 * 4096)
  | .outside => 2^39 - 8192

private def firmware : Limit → Nat
  | .exhausted => 4096
  | .outside => 0x200000

private def hw (k : Limit) : Family.Hardware :=
  ⟨bank k,10000000,fun _ => 0,fun i => i == 0⟩

def input (k : Limit) : Input machine (hardwareFile (hw k)) (pa k) (firmware k) where
  resources := ⟨bank k,[0]⟩
  decoded := by
    rw [hardware_resources (hw k) (by cases k <;> decide +kernel)]
    kernel_rfl
  placement := by cases k <;> decide +kernel
  distinct := by change [0].Nodup; decide
  present := by simp; decide
  supported := by cases k <;> decide +kernel

def endpoint : Limit → PAddr
  | .exhausted => Borrow.Commit.panicPC
  | .outside => Descriptor.loopPC

theorem exhausted :
    let b := (input .exhausted).config
    Descriptor.covered b ∧ ((Pools.Cursors.afterMetadata b).step 4096).1 = none ∧
    Borrow.Mapping.dest b = Borrow.Commit.panicPC := by decide +kernel

theorem outside :
    let b := (input .outside).config
    room b ∧ ¬ Descriptor.covered b ∧
    (selectedCursor b).tail = 2^39 ∧ Input.descriptorCount b = 0 := by
  decide +kernel

theorem supervisor {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (k : Limit) :
    let i := input k
    let cpu : Fin i.config.harts := ⟨0,by change 0 < 1; decide⟩
    ∃ n, i.supervisorEntry cpu image GF
      { i.descriptorPoint cpu image n with pc := endpoint k }
      Input.logConfig (Binary.resumeAt (Input.metadataToken i.config (i.hart cpu))) := by
  let choice : Selection machine (hardwareFile (hw k)) (pa k) (firmware k) 0 :=
    ⟨input k,⟨0,by change 0 < 1; decide⟩,rfl⟩
  exact KernelSafety.atPC (hardwareKernelSafety (GF := GF) (hw k)) choice
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
    (by cases k <;> decide +kernel)

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``exhausted,``outside,``supervisor] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.Regression.DescriptorLimits
