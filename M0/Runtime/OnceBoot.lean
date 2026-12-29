import M0.Runtime.Continuation

/-! Connect both Once acquisitions to the original boot image. The reset
and direct supervisor entry points share the same continuation. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def oncePoint (img : Image) : Checkpoint GF :=
  ⟨(rv_pc% KA.infoSlow [49]), i.onceState k img⟩

abbrev oncePrefix (img : Image) := i.prefixTo k (i.oncePoint (GF := GF) k img)

abbrev supervisorToOnce (img : Image) := i.supervisorTo k img (i.oncePoint (GF := GF) k img)

theorem supervisorOnceWitness [Reset.StubWindow] (img : Image) (hc : OnceCode img)
    (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToOnce (GF := GF) k img := by
  intro firmware σ
  dsimp only
  intro hb
  let cpu := i.hart k
  let f := Reset.landAt (bootHid cpu) pa (bootLand cpu)
  have seed := Reset.witnessAt cpu
  have enabled := HandoffAt.enabled (GF := GF) (seed.handoffAt (bootHid cpu) pa)
  have hk : Config (GF := GF) (afterService f) :=
    Sbi.post_config enabled (seed.readyAt _ _) _
  have boot := i.supervisorWitness (GF := GF) k img hc.toParser fits reserved mapped firmware σ hb
  have cont := i.treeToOnce k f hk mapped img hc fits (Reset.reference.overlay firmware)
    iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu f)
  dsimp only [oncePrefix, prefixTo, oncePoint]
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply boot
  iframe Hm Hr HT
  iapply cont $$ HΦ

variable (a : Reset.Args)

theorem fromResetToOnce [Reset.StubWindow] (h : i.Stub k a)
    (img : Image) (hc : OnceCode img) (fits : img.fits i.config = true)
    (firmware : BootImage) (σ : MState)
    (hb : bootFacts (i.initial img (a.overlay firmware)) σ)
    (hs : Reset.Seed (σ.regs (i.hart k))) :
    let f := σ.regs (i.hart k)
    i.oncePrefix (GF := GF) k img (i.initial img (a.overlay firmware)) σ f
      (Reset.landAt a.hid a.blob f) := by
  let cpu := i.hart k
  let f := σ.regs cpu
  let land := Reset.landAt a.hid a.blob f
  have boot := i.fromResetToTree (GF := GF) k a h img hc.toParser fits firmware σ hb hs
  have hk : Config (GF := GF) (afterService land) :=
    Sbi.post_config (HandoffAt.enabled (i.handoff k a h hs)) (hs.readyAt _ _) _
  have cont := i.treeToOnce k land hk h.reachable.mapped img hc fits (a.overlay firmware)
    iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu f)
  unfold treePrefix at boot
  dsimp only [oncePrefix, prefixTo, oncePoint]
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply boot
  iframe Hm Hr HT
  iapply cont $$ HΦ

/-- At the continuation the seven published doublewords are the linear
pointer, the exact file length and five pairs of decoded header fields. -/
abbrev bootToOnce (img : Image) := i.bootTo k a img (i.oncePoint (GF := GF) k img)

theorem onceWitness [Reset.StubWindow] (h : i.Stub k a) (img : Image)
    (hc : OnceCode img) (fits : img.fits i.config = true) :
    i.bootToOnce (GF := GF) k a img := by
  intro firmware g
  have hb := bootShape_bootWitness (i.initial img (a.overlay firmware)) g
  have seed := Reset.witnessAt (i.hart k)
  exact ⟨hb, i.fromResetToOnce k a h img hc fits firmware _ hb.2.2.1 seed,
    i.recordStart.1, i.recordStart.2, i.storedId k, h.mapped⟩

end M0.Runtime.Input
