import M0.DeviceTree.TreeBoot

/-! A direct supervisor handoff with an in-memory SBI handler. The
reference firmware occupies the reserved bytes, but execution starts
at the ELF entry. The handoff registers are independent of the two
immediates used by the reset program. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def supervisorToTree (img : Image) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    let cpu := i.hart k
    let f := Reset.landAt (bootHid cpu) pa (bootLand cpu)
    bootFacts real σ →
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
      regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ∗
      resumeAt cpu (afterService f) Rust.fdtReturn
        (i.treeState k f iprop(real.pool (afterTree (afterConsole kernelRAM) pa).free ∗
          Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu f))
      ⊢ wpLoop (GF := GF) cpu

theorem supervisorWitness [Reset.StubWindow] (img : Image) (hc : Parser img)
    (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToTree (GF := GF) k img := by
  intro firmware σ
  dsimp only
  intro hb
  let cpu := i.hart k
  let f := Reset.landAt (bootHid cpu) pa (bootLand cpu)
  let real := i.initial img (Reset.reference.overlay firmware)
  have seed := Reset.witnessAt cpu
  have entry : i.Handoff k f := seed.handoffAt _ _
  have service : Sbi.Service cpu (f .mtvec) (Sbi.fallbackAt (GF := GF) Reset.vector) :=
    Sbi.fallback_service_at cpu Reset.vector (Reset.StubWindow.ram (by decide)) (by decide)
  have install := Reset.reference.reserve (GF := GF) real afterBss
    (i.overlayInstalled Reset.reference reserved img firmware) Reset.fits_program Reset.fits_handler
  have reserve : real.pool afterBss.free ⊢@{IProp GF}
      |==> (Sbi.fallbackAt Reset.vector ∗ real.pool kernelRAM.free) := by
    iintro Hpool
    imod install $$ Hpool with ⟨_, Hwords, Hpool⟩
    imodintro
    icases kernelRAM_afterStub (GF := GF) real $$ Hpool with Hpool
    iframe Hpool
    iapply Reset.handler $$ Hwords
  exact i.fromHandoffToTree k f entry (seed.readyAt _ _) seed.tc mapped img hc fits
    (Reset.reference.overlay firmware) _ service (by change BitVec.extractLsb' 0 2 Reset.vector = _; decide)
    _ kernelMemory reserve σ hb

end M0.Runtime.Input
