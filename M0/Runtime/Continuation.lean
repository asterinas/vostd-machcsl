import M0.Runtime.Once

/-! Share the startup hypotheses between successive checkpoints. A new
segment supplies one Iris entailment for both firmware entry paths. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

structure Checkpoint (GF : BundledGFunctors) where
  pc : PAddr
  state : RegFile → BootImage → IProp GF → IProp GF

namespace Input
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def prefixTo (goal : Checkpoint GF) (real : BootImage) (σ : MState) (start land : RegFile) : Prop :=
  let cpu := i.hart k
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) cpu) start ∗ ctxTok cpu curCtx ∗
    resumeAt cpu (afterService land) goal.pc
      (goal.state land real iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu start))
    ⊢ wpLoop (GF := GF) cpu

def advances (img : Image) (src dst : Checkpoint GF) : Prop :=
  ∀ (land : RegFile), Config (GF := GF) (afterService land) →
    ∀ (firmware : BootImage) (rest : IProp GF),
    let real := i.initial img firmware
    resumeAt (i.hart k) (afterService land) dst.pc (dst.state land real rest) ⊢
    resumeAt (i.hart k) (afterService land) src.pc (src.state land real rest)

private theorem extendPrefix {img : Image} {src dst : Checkpoint GF}
    (step : i.advances k img src dst) (firmware : BootImage) (σ : MState) (start land : RegFile)
    (hk : Config (GF := GF) (afterService land))
    (prev : i.prefixTo k src (i.initial img firmware) σ start land) :
    i.prefixTo k dst (i.initial img firmware) σ start land := by
  have cont := step land hk firmware iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs (i.hart k) start)
  unfold prefixTo at prev ⊢
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def supervisorTo (img : Image) (goal : Checkpoint GF) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    let cpu := i.hart k
    let f := Reset.landAt (bootHid cpu) pa (bootLand cpu)
    bootFacts real σ → i.prefixTo k goal real σ f f

theorem extendSupervisor [Reset.StubWindow] {img : Image} {src dst : Checkpoint GF}
    (prev : i.supervisorTo k img src) (step : i.advances k img src dst) :
    i.supervisorTo k img dst := by
  intro firmware σ
  dsimp only
  intro hb
  let cpu := i.hart k
  let f := Reset.landAt (bootHid cpu) pa (bootLand cpu)
  have seed := Reset.witnessAt cpu
  have enabled := HandoffAt.enabled (GF := GF) (seed.handoffAt (bootHid cpu) pa)
  have hk : Config (GF := GF) (afterService f) :=
    Sbi.post_config enabled (seed.readyAt _ _) _
  exact i.extendPrefix k step _ σ f f hk (prev firmware σ hb)

variable (a : Reset.Args)

def bootTo (img : Image) (goal : Checkpoint GF) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    let f := state.m.regs (i.hart k)
    bootShape real g state ∧
    i.prefixTo k goal real state.m f (Reset.landAt a.hid a.blob f) ∧
    record pa dt 0 = Rust.linearVA pa ∧ (record pa dt 1).toNat = dt.size ∧
    (BitVec.extractLsb' 0 32 (bootHid (i.hart k))).toNat = i.resources.ids.get k ∧
    pa.toNat + dt.size ≤ 2^39

theorem extendReset [Reset.StubWindow] (h : i.Stub k a) {img : Image} {src dst : Checkpoint GF}
    (prev : i.bootTo k a img src) (step : i.advances k img src dst) :
    i.bootTo k a img dst := by
  intro firmware g
  have prev := prev firmware g
  dsimp only at prev ⊢
  have seed := Reset.witnessAt (i.hart k)
  have hk : Config (GF := GF) (afterService (Reset.landAt a.hid a.blob (bootLand (i.hart k)))) :=
    Sbi.post_config (HandoffAt.enabled (i.handoff k a h seed)) (seed.readyAt _ _) _
  exact ⟨prev.1, i.extendPrefix k step _ _ _ _ hk prev.2.1, prev.2.2⟩

end Input
end M0.Runtime
