import Verification.M0.Regression.Audit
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

/-- These are layout checks on an 8 MiB bank. They exercise both sides
of the RCU threshold without requiring a large DTB in the test suite. -/
private def maskConfig (large : Bool) : BootConfig :=
  ⟨⟨0x80000000,8 * 2^20⟩,if large then 129 else 128,0x200000,0x200000,0x20000⟩

theorem maskThreshold (large : Bool) :
    let b := maskConfig large
    Geometry.Suitable b ∧ image.fits b = true ∧ DirectReady b ∧
    Kspace.Table.Boot.KernelStart.prepared b = true ∧
    Runtime.Late.Rcu.Monitor.Resize.checkpoint b =
      (if large then KA.monitorGrow else KA.monitorResize) := by
  cases large <;> dsimp only <;> decide +kernel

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

open Kspace.Table

omit [CurCtx] in
/-- The last 1 GiB slot holds 511 medium leaves and a pointer to
511 base pages. The last base-page slot remains empty. -/
theorem belowBoundary :
    let b := (input false).config
    Boot.Linear.count b = 511 ∧ Boot.Linear.Fill.descriptorLevel b = 3 ∧
    Boot.Linear.Fill.descriptorEnd b = 0xffffe00200000000 ∧
    (Boot.DescriptorMap.guard b).index = 2 ∧
    Boot.Linear.tailPage b = .large .second ∧ Boot.Linear.Fill.slots b = 511 ∧
    Boot.Linear.Fill.endAt b = 2^39 - 4096 ∧ Boot.Linear.Fill.childSlots b = 511 ∧
    ∀ word : PAddr, Enter.selected (Boot.Linear.table word (Boot.Linear.count b)) 511 = 0 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by kernel_rfl,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  intro word
  exact Boot.Linear.unused word (by decide +kernel)

theorem linearPrefix :
    let i := input false
    let k := cpu false
    ∃ n, i.kernelTo k image (directPoint (GF := GF) i k n) (directConfig i.config) directResume := by
  obtain ⟨active,writable,enough⟩ := covered false
  have small : (input false).config.limit.toNat < 2^39 := by rw [limits.1]; decide
  exact LogSafety.directKernel (hardwareLog (GF := GF) (hw false)) (sel false)
    (by decide +kernel) (geo false) ⟨active,writable,enough,small⟩

-- The reset stub's signed AUIPC cannot encode the placement at 4 GiB.
-- Exercise all leaf sizes and the rounding of the descriptor interval.
inductive Ending where
  | whole
  | base
  | manyBase
  | tiny
  | medium
  | lastSlot
  | oneMore
  | mixed

-- Place the DTB near the top of each bank so the low allocator has
-- room for the descriptor array of the entire advertised bank.
private def stub : Ending → Reset.Args
  | .tiny => regression_stub 13 0x3e00
  | .medium => regression_stub 13 0x7e00
  | .lastSlot | .oneMore => regression_stub 13 0x27e00
  | _ => regression_stub 13 0x3fe00

private def visible : Ending → RamBank
  | .whole => ⟨0x80000000,2^30⟩
  | .base => ⟨0x80000000,2^30 + 4096⟩
  | .manyBase => ⟨0x80000000,2^30 + 511 * 4096⟩
  | .tiny => ⟨0x80000000,64 * 2^20⟩
  | .medium => ⟨0x80000000,128 * 2^20⟩
  | .lastSlot => ⟨0x80000000,640 * 2^20⟩
  | .oneMore => ⟨0x80000000,640 * 2^20 + 4096⟩
  | .mixed => ⟨0x80000000,2^30 + 2^21 + 4096⟩

private def small (e : Ending) : Family.Hardware := { hw false with ram := visible e }
private def start (e : Ending) :
    Selection machine (hardwareFile (small e)) (stub e).blob 0x200000 (stub e).hid.toNat where
  input := {
    resources := ⟨visible e,[13]⟩
    decoded := by
      rw [hardware_resources (small e) (by cases e <;> decide +kernel)]
      kernel_rfl
    placement := by cases e <;> decide +kernel
    distinct := by change [13].Nodup; decide
    present := by simp; decide
    supported := by cases e <;> decide +kernel }
  index := ⟨0,by change 0 < 1; decide⟩
  selected := by cases e <;> kernel_rfl

omit [CurCtx] in
theorem endpoints (e : Ending) :
    let b := (start e).input.config
    let bytes := Metadata.Descriptor.amount b
    let slots := Boot.Linear.Fill.slots b
    let mapped := Boot.Linear.Fill.endAt b
    (Boot.DescriptorMap.guard b).index = (if e matches .tiny then 0 else 1) ∧
    mapped = b.limit.toNat ∧ (Boot.DescriptorMap.width b).width = 4096 ∧
    Boot.DescriptorMap.mappedLeaves b = (if e matches .tiny then 256 else 512) ∧
    (Boot.DescriptorMap.following b).bytes.toNat =
      (match e with
       | .tiny | .medium | .lastSlot => 0
       | .whole => 4 * 2^20
       | .oneMore => 2^21 + 4096
       | .base => 8 * 2^20 + 4096
       | .manyBase => 8 * 2^20 + 8 * 4096
       | .mixed => 8 * 2^20 + 9 * 4096) ∧
    M0.Runtime.Late.Rcu.Monitor.Resize.checkpoint b =
      (match e with
       | .tiny | .medium => M0.KA.monitorResize
       | .lastSlot => AllocEntry.allocatePC
       | _ => KA.cursorMap) ∧
    Boot.KernelStart.prepared b = (match e with | .tiny | .medium => true | _ => false) ∧
    match e with
    | .whole => Boot.Linear.count b = 3 ∧ slots = 0 ∧ bytes = 16 * 2^20
    | .base | .manyBase => Boot.Linear.count b = 3 ∧
        (Boot.Linear.tailPage b).level = 1 ∧ slots = (if e matches .base then 1 else 511) ∧
        bytes = 16 * 2^20 + (if e matches .base then 4096 else 8 * 4096)
    | .tiny => Boot.Linear.count b = 2 ∧ slots = 32 ∧ bytes = 2^20
    | .medium => Boot.Linear.count b = 2 ∧
        (Boot.Linear.tailPage b).level = 2 ∧ slots = 64 ∧ bytes = 2^21
    | .lastSlot => slots = 320 ∧ bytes = 10 * 2^20 ∧ Boot.DescriptorMap.Chain.fuel b = 4
    | .oneMore => slots = 320 ∧ bytes = 10 * 2^20 + 4096 ∧ Boot.DescriptorMap.Chain.fuel b = 3
    | .mixed => Boot.Linear.count b = 3 ∧
        (Boot.Linear.tailPage b).level = 2 ∧ slots = 1 ∧ bytes = 16 * 2^20 + 9 * 4096 ∧
        Boot.Linear.Fill.childSlots b = 1 := by
  cases e <;> dsimp only <;> decide +kernel

theorem resetPrefix (e : Ending) :
    let i := (start e).input
    let k := (start e).index
    ∃ n, i.resetEntry k (stub e) image (directPoint (GF := GF) i k n) (directConfig i.config) directResume :=
  LogSafety.directReset (hardwareLog (GF := GF) (small e)) (a := stub e) (start e)
    (by cases e <;> constructor <;> decide +kernel) (by cases e <;> decide +kernel)
    (by cases e <;> decide +kernel) (by cases e <;> constructor <;> decide +kernel)

run_cmd M0.Regression.audit [``supervisor,``belowBoundary,``linearPrefix,``endpoints,``resetPrefix]

end M0.Regression.DirectMap
