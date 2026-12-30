import M0.Runtime.Kernel.Service
import M0.Runtime.Kernel.Proof

/-! Link the firmware-independent continuation either to a direct supervisor
handoff or to the verified machine-mode program. The latter supplies the
same service with the trap words obtained from the initial memory. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped Format

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] {img : Image}

variable [Reset.StubWindow]

/-- The concrete firmware is a witness of the service interface. -/
def stubFirmware (GF : BundledGFunctors) [MachGS hlc GF] [CurCtx] : i.Firmware k GF where
  regs := i.handoffFile k
  resource := Sbi.fallbackAt Reset.vector
  entry := (Reset.witnessAt (i.hart k)).handoffAt _ _
  registers := i.referenceRegisters k
  ready := (Reset.witnessAt (i.hart k)).readyAt _ _
  control := (Reset.witnessAt (i.hart k)).tc
  direct := by change BitVec.extractLsb' 0 2 Reset.vector = 0#2; decide +kernel
  service := Sbi.fallback_service_at _ Reset.vector (Reset.StubWindow.ram (by decide)) (by decide)

/-- At a direct handoff even the reference firmware needs only the
handler. No machine-mode initializer is executed on this route. -/
theorem providesStub (a : Reset.Args) (img : Image) (firmware : BootImage)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor) :
    i.Provides k img (i.stubFirmware k GF) (a.overlay firmware) := by
  let real := i.initial img (a.overlay firmware)
  have installed : Sbi.InstalledAt real Reset.vector := by
    intro p hp
    change 0x80000100 ≤ p ∧ p < 0x80000100 + 20 at hp
    have hit : Reset.pc.toNat ≤ p ∧ p < Reset.pc.toNat + Reset.size := by
      change 0x80000000 ≤ p ∧ p < 0x80000000 + 0x114
      omega
    change (i.initial img (a.overlay firmware)).byte p = Sbi.fallbackByte (p - 0x80000100)
    rw [i.overlayInstalled a reserved img firmware p hit]
    unfold Reset.Args.byte
    change (if p - 0x80000000 < 0x100 then _ else Sbi.fallbackByte (p - 0x80000000 - 0x100)) = _
    rw [ite_eq_right (by omega),Nat.sub_sub]
  exact Sbi.reserveService (Reset.StubWindow.ram (by decide)) (by decide) (by decide +kernel) installed

/-- The selected-hart replay seed agrees with the registers produced by
MRET. The machine code itself is run by `findWitness` via `Reset.handoffAt`. -/
theorem resetStubCorrect (a : Reset.Args) (args : i.Stub k a)
    (img : Image) (code : FindCode img) (fits : img.fits i.config = true) :
    Reset.landAt a.hid a.blob (bootLand (i.hart k)) = (i.stubFirmware k GF).regs ∧
    i.bootToFind (GF := GF) k a img := by
  refine ⟨?_,i.findWitness k a args img code fits⟩
  rw [args.id,args.address]
  rfl

def referenceEntry (img : Image) (pt : Checkpoint GF) (post : RegFile → MConf)
    (resume : KernelResume GF) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    let f := i.handoffFile k
    let cpu := i.hart k
    bootFacts real σ →
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
      regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ∗
      resume cpu (post f) pt.pc (pt.state f real iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu f))
      ⊢ wpLoop (GF := GF) cpu

theorem referenceBoundary (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (run : i.boundary k img (i.supervisorEntry k img GF)) :
    i.boundary (GF := GF) k img (i.referenceEntry k img) := by
  refine boundary.map i k run ?_
  intro pt post resume step firmware σ
  dsimp only
  intro facts
  exact step (i.stubFirmware k GF) (Reset.reference.overlay firmware) σ
    (i.providesStub k Reset.reference img firmware reserved) facts.1

def resetEntry (a : Reset.Args) (img : Image) (pt : Checkpoint GF) (post : RegFile → MConf)
    (resume : KernelResume GF) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    let cpu := i.hart k
    let start := state.m.regs cpu
    let land := Reset.landAt a.hid a.blob start
    bootShape real g state ∧
    (memCells (MachGS.era (hlc := hlc) (GF := GF)) state.m.mem ∗
      regCellsNoPins (regName (GF := GF) cpu) start ∗ ctxTok cpu curCtx ∗
      resume cpu (post land) pt.pc (pt.state land real iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu start))
      ⊢ wpLoop (GF := GF) cpu) ∧
    record pa dt 0 = Rust.linearVA pa ∧ (record pa dt 1).toNat = dt.size ∧
    (BitVec.extractLsb' 0 32 (bootHid cpu)).toNat = i.resources.ids.get k ∧ pa.toNat + dt.size ≤ 2^39

/-- Attach the checked reset stub to any firmware-independent checkpoint. -/
theorem resetOfFlow (a : Reset.Args) (args : i.Stub k a) (code : FindCode img)
    (fits : img.fits i.config = true) {pt : Checkpoint GF} {post : RegFile → MConf}
    {resume : KernelResume GF} (step : i.Flow k img pt post resume) :
    i.resetEntry k a img pt post resume := by
  obtain ⟨eq,entry⟩ := i.resetStubCorrect (GF := GF) k a args img code fits
  intro firmware g
  obtain ⟨shape,before,rest⟩ := entry firmware g
  refine ⟨shape,?_,rest⟩
  have cont := step (i.stubFirmware k GF) (a.overlay firmware)
    (unusedRegs (GF := GF) (i.hart k) (bootLand (i.hart k)))
  unfold prefixTo at before
  dsimp only [findPoint,bootWitness] at before ⊢
  rw [eq] at before ⊢
  dsimp only [stubFirmware] at cont before ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply before
  iframe Hm Hr HT
  iapply cont $$ HΦ

theorem resetBoundary (a : Reset.Args) (args : i.Stub k a) (code : FindCode img)
    (fits : img.fits i.config = true) (run : i.boundary k img (i.execution k img GF)) :
    i.boundary (GF := GF) k img (i.resetEntry k a img) :=
  boundary.map i k run fun _ _ _ => i.resetOfFlow k a args code fits

abbrev descriptorSupervisor (img : Image) (n : Nat) :=
  i.referenceEntry k img (i.descriptorPoint (GF := GF) k img n) logConfig
    (Binary.resumeAt (metadataToken i.config (i.hart k)))

abbrev descriptorReset (img : Image) (a : Reset.Args) (n : Nat) :=
  i.resetEntry k a img (i.descriptorPoint (GF := GF) k img n) logConfig
    (Binary.resumeAt (metadataToken i.config (i.hart k)))

end M0.Runtime.Input
