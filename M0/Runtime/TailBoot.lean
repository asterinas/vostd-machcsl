import M0.Runtime.Tail

/-! Instantiate the execution checker on the same loaded image and hart
as the prefix proof. Both entry points reach the same supervisor state. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    [Reset.StubWindow] (img : Image) (p : Replay.Program) (goal : Goal)

private theorem reached (hc : ProgramCode img p) (fits : img.fits i.config = true)
    (ok : i.tailOK img = true) (accept : i.accepts k img p goal = true)
    (firmware : BootImage) (σ : MState) (start land : RegFile)
    (hf : land = i.handoffFile k) (hk : Config (GF := GF) (afterService land))
    (prev : i.prefixTo k (i.findPoint (GF := GF) k img) (i.initial img firmware) σ start land) :
    i.prefixTo k (i.tailPoint (GF := GF) k img p goal) (i.initial img firmware) σ start land := by
  have cont := i.runTo k img p goal hc fits ok accept land (congrArg (i.tailStart k img) hf) hk firmware
    iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs (i.hart k) start)
  unfold prefixTo at prev ⊢
  dsimp only [findPoint, tailPoint] at cont prev ⊢
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

theorem supervisorRun (hc : ProgramCode img p) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39)
    (ok : i.tailOK img = true) (accept : i.accepts k img p goal = true) :
    i.supervisorTo k img (i.tailPoint (GF := GF) k img p goal) := by
  intro firmware σ
  dsimp only
  intro hb
  let cpu := i.hart k
  let f := i.handoffFile k
  have seed := Reset.witnessAt cpu
  have enabled := HandoffAt.enabled (GF := GF) (seed.handoffAt (bootHid cpu) pa)
  have hk : Config (GF := GF) (afterService f) :=
    Sbi.post_config enabled (seed.readyAt _ _) _
  exact i.reached k img p goal hc fits ok accept _ σ f f rfl hk
    (i.supervisorFindWitness k img hc.toFindCode fits reserved mapped firmware σ hb)

theorem bootRun (a : Reset.Args) (h : i.Stub k a)
    (hc : ProgramCode img p) (fits : img.fits i.config = true)
    (ok : i.tailOK img = true) (accept : i.accepts k img p goal = true) :
    i.bootTo k a img (i.tailPoint (GF := GF) k img p goal) := by
  intro firmware g
  have prev := i.findWitness (GF := GF) k a h img hc.toFindCode fits firmware g
  dsimp only at prev ⊢
  have seed := Reset.witnessAt (i.hart k)
  have hk : Config (GF := GF) (afterService (Reset.landAt a.hid a.blob (bootLand (i.hart k)))) :=
    Sbi.post_config (HandoffAt.enabled (i.handoff k a h seed)) (seed.readyAt _ _) _
  have hf : Reset.landAt a.hid a.blob (bootLand (i.hart k)) = i.handoffFile k := by
    rw [h.id, h.address]
    rfl
  exact ⟨prev.1, i.reached k img p goal hc fits ok accept _ _ _ _ hf hk prev.2.1, prev.2.2⟩

end M0.Runtime.Input
