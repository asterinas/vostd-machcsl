import M0.Boot.Handoff
import M0.Boot.Paging.SwitchPath

/-! One continuous Iris proof from the SBI handoff through the first
high instruction. None of the intermediate states of the concrete
Sail trace are hypotheses of this theorem. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

def finalRegs (r : RegMap) : RegMap :=
  (Switch.jumpRegs (Bare.fenceRegs r)).set 5#5 (PcRel.upper highPC KA.bssStart)

/-- The fallback pointer and kernel offset are not part of the high
Sv48 walk. They stay owned along with the identity mapping. -/
def spareStores : Stores :=
  [((KA.highPA KA.loadedOffset), 0xffffffff00000000), ((KA.fallbackL3 + 0xff0), kPtr KA.l2PPN)]

variable [platform : Board]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- All code windows and mutable physical words required at handoff.
The code windows have persistent ownership and may overlap. -/
def Image.bootMemory (img : Image) : IProp GF := iprop%
  Bare.text img Bare.entryPC Bare.prefixRows ∗ Switch.windows img Switch.rows ∗
  imgBytes highPA 4 (img.word highPA.toNat) ∗ Bare.cells (Bare.before img) bootStores ∗
  bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (img.pte [] KA.rootPageTable)

/-- The continuation receives all five stored words. The three used
by the high walk are packaged with the TLB and token in `highPage`. -/
def afterBoot (cpu : CPU) (c : MConf) (r : RegMap) : IProp GF := iprop%
  confCells cpu (DFrac.own 1) .Supervisor (Switch.enabled c) -∗ clockCells cpu -∗
  pcIs cpu (highPC + 4) -∗ highPage cpu (DFrac.own 1) -∗ gprFile cpu (finalRegs r) -∗
  Bare.cells Bare.after spareStores -∗
  bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) -∗ wpLoop cpu

def Image.bootBlock (img : Image) (cpu : CPU) (f : RegFile) : Prop :=
  img.bootMemory ∗ confCells cpu (DFrac.own 1) .Supervisor (MConf.ofRegs f) ∗ clockCells cpu ∗
    pcIs cpu (f .PC) ∗ ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] (f .tlb) ∗
    gprFile cpu (handoffRegs f) ∗ afterBoot cpu (MConf.ofRegs f) (handoffRegs f)
    ⊢ wpLoop (GF := GF) cpu

private theorem high_from_stores (img : Image) (cpu : CPU) (tlb : Tlb) (ht : IdentityCache tlb) :
    ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ Bare.cells Bare.after bootStores
      ⊢ highPage (GF := GF) cpu (DFrac.own 1) ∗ Bare.cells Bare.after spareStores := by
  have h := high_page_intro (GF := GF) img cpu (DFrac.own 1) tlb ht.low
  have words : bootStores =
      [((KA.highPA KA.loadedOffset), 0xffffffff00000000),
       ((KA.bootL2 + 8), img.pte bootStores.reverse (KA.bootL2 + 8)),
       ((KA.fallbackL3 + 0xff0), kPtr KA.l2PPN),
       ((KA.bootL3 + 0xff0), img.pte bootStores.reverse (KA.bootL3 + 0xff0)),
       ((KA.rootPageTable + 0xff8), img.pte bootStores.reverse (KA.rootPageTable + 0xff8))] := by rfl
  rw [words]
  simp only [spareStores, Bare.cells, Bare.after]
  iintro ⟨HT, Htlb, Hoff, H1, Hfallback, H2, H3, _⟩
  isplitl [HT Htlb H1 H2 H3]
  · iapply h
    iframe HT Htlb H1 H2 H3
  · iframe Hoff Hfallback

theorem boot_block [BootWindow] (img : Image) (cpu : CPU) (f : RegFile) {hartId blob : BitVec 64}
    (h : HandoffAt f hartId blob)
    (hp : Bare.matchesELF img Bare.entryPC Bare.prefixRows = true)
    (hs : Switch.codeOK img Switch.rows = true)
    (hi : img.pte [] KA.rootPageTable = bootLeaf 0)
    (hw : img.word highPA.toNat = highRow.word) :
    img.bootBlock (GF := GF) cpu f := by
  have hc := h.bare (GF := GF)
  obtain ⟨hpc, _, _, _, _, _, _, htlb, he, hmie, _, _⟩ := h
  have ht : IdentityCache (f .tlb) := by
    intro i hi e heq
    have hn := Option.isNone_iff_eq_none.mp (htlb ⟨i, hi⟩)
    rw [hn] at heq
    cases heq
  let c := MConf.ofRegs f
  let r := handoffRegs f
  have h1 := Bare.prefix_wp img cpu c r hc hmie he hp
  have h2 := Switch.switch_path cpu c (Bare.fenceRegs r) hc hmie he img hs
  have h3 := high_step img hw cpu (DFrac.own 1) (Switch.enabled c)
    (Switch.jumpRegs (Bare.fenceRegs r)) (Switch.enabled_ok hc he) hmie he
  unfold Image.bootBlock Image.bootMemory afterBoot finalRegs
  rw [hi, hpc]
  unfold Bare.block Bare.resume at h1
  unfold Switch.resumeAt at h2
  unfold Image.highStep at h3
  iintro ⟨⟨Htext, Hswitch, Hhigh, Hcells, Hlow⟩, Hc, Hclk, Hp, HT, Htlb, Hr, HΦ⟩
  iapply h1
  iframe Htext Hc Hclk Hp HT Hr Hcells
  iintro Hc Hclk Hp HT Hr Hcells
  iapply h2
  iframe Hswitch Hc Hclk Hp Hr
  isplitl [HT Hlow Htlb]
  · rw [identity_open]
    isplitl [HT Hlow]
    · iframe HT Hlow
    iexists (f .tlb)
    iframe Htlb
    ipureintro
    exact ht
  iintro Hc Hclk Hp HI Hr
  rw [identity_open]
  icases HI with ⟨⟨HT, _, Hlow⟩, %tlb, Htlb, %ht'⟩
  icases high_from_stores img cpu tlb ht' $$ [HT Htlb Hcells] with ⟨Hpage, Hspare⟩
  · iframe HT Htlb Hcells
  iapply h3
  iframe Hhigh Hc Hclk Hp Hpage Hr
  inext
  iintro Hc Hclk Hp ⟨Hpage, Hr⟩
  iapply HΦ $$ Hc Hclk Hp Hpage Hr Hspare Hlow

end M0
