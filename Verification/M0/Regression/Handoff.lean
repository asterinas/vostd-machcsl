import Verification.M0

/-! A supervisor-only board. Both the old reset PC and its trap vector fall
outside DRAM. The ELF is unchanged. Only the five-word handler is installed. -/
namespace M0.Regression.Handoff
open MachCSL LeanRV64D M0.Runtime M0.Runtime.Reloc M0.FileChecks M0.Mapped
open M0.Artifact (image)
open Iris Iris.BI

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private def board : MachineConfig := ⟨16,⟨0x80100000,128*2^20⟩⟩
local instance : Board where
  hw := board
  compatible := ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩
local instance : BootWindow where
  covered := ⟨by decide,by decide⟩
  below := by decide

example : ¬ Reset.StubWindow := fun h => (by decide : machine.ram.base ≠ Reset.pc.toNat) h.base
example : ¬ inRam Reset.vector 20 := by decide

private def hw : Family.Hardware := ⟨board.ram,10000000,fun _ => 13,fun i => i == 0⟩
private def target := hardwareFile hw
private def i : Input machine target 0x87f00000 0x100000 where
  resources := ⟨board.ram,[13]⟩
  decoded := by
    rw [target,hardware_resources hw (by decide +kernel)]
    kernel_rfl
  placement := by decide
  distinct := by decide
  present := by simp; decide
  supported := by decide +kernel

private def k : Fin i.config.harts := ⟨0,by decide +kernel⟩
private def sel : Selection machine target 0x87f00000 0x100000 13 := ⟨i,k,rfl⟩
private def vec : PAddr := 0x80101000
private def program : BootImage where
  byte p := if vec.toNat ≤ p ∧ p < vec.toNat + 20 then Sbi.fallbackByte (p - vec.toNat) else 0

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private def handoff (GF : BundledGFunctors) [MachGS hlc GF] [CurCtx] : i.Firmware k GF where
  regs := (((i.handoffFile k).set .mtvec vec).set .x30 17).set .x31 42
  resource := Sbi.fallbackAt vec
  entry := (Reset.witnessAt (i.hart k)).handoffAt _ _
  registers := i.referenceRegisters k
  ready := (Reset.witnessAt (i.hart k)).readyAt (bootHid (i.hart k)) 0x87f00000
  control := (Reset.witnessAt (i.hart k)).tc
  direct := by change BitVec.extractLsb' 0 2 vec = 0#2; decide
  service := Sbi.fallback_service_at _ vec (by decide) (by decide)

private theorem owns : i.Provides k image (handoff GF) program := by
  have installed : Sbi.InstalledAt (i.initial image program) vec := by
    intro p hp
    have lo : p < i.config.kernelFloor :=
      Nat.lt_of_lt_of_le hp.2 (by decide +kernel)
    have hi : p < (0x87f00000 : PAddr).toNat :=
      Nat.lt_of_lt_of_le hp.2 (by decide)
    simp only [Input.initial,program,ite_eq_right (not_and_of_not_left _ (Nat.not_le.mpr lo)),
      ite_eq_right (not_and_of_not_left _ (Nat.not_le.mpr hi)),ite_eq_left hp]
  exact Sbi.reserveService (GF := GF) (real := i.initial image program) (vec := vec) (by decide) (by decide) (by decide +kernel) installed

omit [CurCtx] in
/-- The shifted DRAM base needs 256 base pages after the 64 full 2 MiB leaves. -/
private theorem endpoint :
    Kspace.Table.Boot.Linear.Fill.slots i.config = 64 ∧
    Kspace.Table.Boot.Linear.Fill.childSlots i.config = 256 ∧
    Kspace.Table.Boot.Linear.Fill.endAt i.config = i.config.limit.toNat ∧
    Kspace.Table.Boot.Linear.Fill.descriptorEnd i.config = 0xffffe00002204000 ∧
    (Kspace.Table.Boot.DescriptorMap.guard i.config).index = 1 ∧
    (Kspace.Table.Boot.DescriptorMap.width i.config).width = 4096 ∧
    Kspace.Table.Boot.DescriptorMap.firstIndex i.config = 4 ∧
    Kspace.Table.Boot.DescriptorMap.mappedLeaves i.config = 508 ∧
    (Kspace.Table.Boot.DescriptorMap.bytesLeft i.config).toNat = 16384 ∧
    (Kspace.Table.Boot.DescriptorMap.following i.config).bytes = 0 ∧
    Kspace.Table.Boot.KernelStart.prepared i.config = true ∧
    Kspace.Table.Boot.KernelStart.finalPC i.config = Kspace.Table.Boot.KernelMap.nextPC := by
  decide +kernel

/-- Consume the actual service and handoff at the strongest ordinary endpoint. -/
theorem supervisor :
    ∃ n, ∀ σ : MState, let real := i.initial image program
      let f := (handoff GF).regs
      let cpu := i.hart k
      σ.mem = machine.ram.imgFlat (machine.ram.bootImage real) →
      memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
        regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ∗
        Binary.resumeAt (Input.metadataToken i.config cpu) cpu (Input.logConfig f)
          (Kspace.Table.Boot.KernelStart.finalPC i.config) ((directPoint i k n).state f real
            iprop(Sbi.fallbackAt vec ∗ unusedRegs cpu f))
        ⊢ wpLoop (GF := GF) cpu := by
  have geo : Geometry.Suitable i.config := by decide +kernel
  have ready : DirectReady i.config := by constructor <;> decide +kernel
  obtain ⟨n,finish⟩ := LogSafety.directKernel (hardwareLog (GF := GF) hw) sel
    (by decide +kernel) geo ready
  refine ⟨n,?_⟩
  intro σ
  dsimp only
  intro memory
  exact finish (handoff GF) program σ owns memory

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := (← Lean.collectAxioms ``supervisor).filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Relocated handoff added dependencies {extra}"

end M0.Regression.Handoff
