import M0.Runtime.Kernel.Registers

/-! Supervisor entry for the linked ELF. Firmware supplies the incoming register
file, owns its service resources and proves the SBI contract. The replay uses
only the integer state left by the prologue, never the firmware CSRs. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 6200000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

structure Firmware (GF : BundledGFunctors) [MachGS hlc GF] [CurCtx] where
  regs : RegFile
  resource : IProp GF
  entry : i.Handoff k regs
  registers : entryRegisters regs
  ready : Sbi.Ready (bootConfS regs)
  control : regs .tcontrol = 0#64
  direct : BitVec.extractLsb' 0 2 (regs .mtvec) = 0#2
  service : Sbi.Service (i.hart k) (regs .mtvec) resource

variable [BootWindow]

theorem Firmware.config (s : i.Firmware k GF) :
    Config (GF := GF) (afterService s.regs) :=
  Sbi.post_config (HandoffAt.enabled s.entry) s.ready _

/-- The service must obtain its memory from the actual image, leaving the
kernel pool intact. The firmware need not use a particular address or code. -/
def Provides (img : Image) (s : i.Firmware k GF) (firmware : BootImage) : Prop :=
  let real := i.initial img firmware
  real.pool afterBss.free ⊢@{IProp GF} |==> (s.resource ∗ real.pool kernelRAM.free)

abbrev KernelResume (GF : BundledGFunctors) := CPU → MConf → PAddr → IProp GF → IProp GF

/-- One continuation for every admissible handoff. The endpoint can change
both the machine configuration (ECALL) and the translation token. -/
def Flow (img : Image) (point : Checkpoint GF)
    (post : RegFile → MConf := afterService) (resume : KernelResume GF := Mapped.resumeAt) : Prop :=
  ∀ (s : i.Firmware k GF) (firmware : BootImage) (extra : IProp GF),
    let real := i.initial img firmware
    let rest := iprop(s.resource ∗ extra)
    resume (i.hart k) (post s.regs) point.pc (point.state s.regs real rest) ⊢
      resumeAt (i.hart k) (afterService s.regs) KA.nodeFind (i.findState k img s.regs real rest)

/-- The public WP begins with the supervisor registers and memory. No
intermediate parser or replay state is a premise. -/
def kernelTo (img : Image) (point : Checkpoint GF)
    (post : RegFile → MConf := afterService) (resume : KernelResume GF := Mapped.resumeAt) : Prop :=
  ∀ (s : i.Firmware k GF) (firmware : BootImage) (σ : MState),
    let real := i.initial img firmware
    let cpu := i.hart k
    i.Provides k img s firmware → σ.mem = machine.ram.imgFlat (machine.ram.bootImage real) →
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
      regCellsNoPins (regName (GF := GF) cpu) s.regs ∗ ctxTok cpu curCtx ∗
      resume cpu (post s.regs) point.pc
        (point.state s.regs real iprop(s.resource ∗ unusedRegs cpu s.regs))
      ⊢ wpLoop (GF := GF) cpu

theorem fromEntry {img : Image} {point : Checkpoint GF} {post : RegFile → MConf}
    {resume : KernelResume GF} (code : FindCode img) (fits : img.fits i.config = true)
    (mapped : pa.toNat + 40 ≤ 2^39) (flow : i.Flow k img point post resume) :
    i.kernelTo k img point post resume := by
  intro s firmware σ
  dsimp only
  intro owns memory
  -- Only the memory projection of the initialization lemma is used.
  -- The register resources below always come from the supplied handoff.
  have facts := (bootShape_bootWitness (i.initial img firmware) (⟨σ,0,true⟩ : GState)).2.2.1
  rw [memory, ← facts.1]
  let f := s.regs
  let rest := iprop(s.resource ∗ unusedRegs (i.hart k) f)
  have cfg := Firmware.config i k s
  have boot := i.fromHandoffToTree k f s.entry s.ready s.control mapped img code.toParser fits
    firmware s.resource s.service s.direct _ kernelMemory owns _ facts
  have once := i.treeToOnce k f cfg mapped img code.toOnceCode fits firmware rest
  have chosen := i.toChosen k img code.toChosenCode fits f cfg firmware rest
  have find := i.toFind k img code fits f cfg firmware rest
  have tail := flow s firmware (unusedRegs (GF := GF) (i.hart k) f)
  dsimp only [oncePoint,chosenPoint,findPoint] at tail find chosen once
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply boot
  iframe Hm Hr HT
  iapply once
  iapply chosen
  iapply find
  iapply tail $$ HΦ

theorem flowRun {img : Image} {p : Replay.Program} {goal : Goal}
    (code : ProgramCode img p) (fits : img.fits i.config = true)
    (ok : i.tailOK img = true) (checked : i.accepts k img p goal = true) :
    i.Flow k img (i.tailPoint (GF := GF) k img p goal) := by
  intro s firmware extra
  exact i.runTo k img p goal code fits ok checked s.regs
    (entryRegisters.start i k s.entry s.registers img) (Firmware.config i k s) firmware iprop(s.resource ∗ extra)

end M0.Runtime.Input
