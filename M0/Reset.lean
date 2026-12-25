import M0.ResetMemory
import M0.ResetPath

/-! CPU 0 from the MachCSL reset witness to the successful return of
Fdt::from_ptr. The machine-mode program, relocated SBI fallback, linked
ELF and firmware DTB share one initial RAM image. This is a WP prefix
with a continuation, for a single hart and the specified reset seed. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def boot (img : Image) (data : Fdt.Header) : BootImage := overlay (img.withDtb data)
def free := afterFdt.takeRange pc size

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Split the reset register file only once. The continuation receives
the supervisor and trap registers after the actual MRET instruction. -/
theorem handoff (f : RegFile) (hs : Seed f) (hr : resetRegsRun hart f) :
    words pc program ∗ regCellsNoPins (regName (GF := GF) hart) f ∗ ctxTok hart curCtx ∗
      (startCells hart (land f) -∗ Sbi.machineCells hart (land f) -∗ unusedRegs hart f -∗ wpLoop hart)
      ⊢@{IProp GF} wpLoop hart := by
  let z := BootGarb.ofRegs f hr.2
  have h := run (GF := GF) z (handoffRegs f) (f .mtvec)
  have hc : bootConfOf z = MConf.ofRegs f := bootConfOf_resetRegsRun hr
  have hu : supervisor z = MConf.ofRegs (land f) := supervisor_land f hr.2
  rw [hc, hu] at h
  have hi := start_machine (GF := GF) hs hr
  unfold hartCells Sbi.machineCells mTrapCells at hi
  rw [hr.1 .PC pc rfl, hs.tc] at hi
  unfold startCells Sbi.machineCells mTrapCells
  rw [show land f .PC = entryPC by rfl, show land f .tlb = f .tlb by rfl,
    show land f .mtvec = vector by rfl, show land f .tcontrol = 0#64 from hs.tc,
    show land f .mcause = f .mcause by rfl, show land f .mtval = f .mtval by rfl,
    show land f .mtval2 = f .mtval2 by rfl, show land f .mtinst = f .mtinst by rfl]
  iintro ⟨Hcode, Hreg, HT, HΦ⟩
  iapply wpLoop_bupd
  imod hi $$ [Hreg HT] with ⟨⟨Hc, Hclk, Hp, HT, Htlb, Hr⟩, ⟨Hv, Htc, Hrest⟩, Hunused⟩
  · iframe Hreg HT
  imodintro
  iapply h
  iframe Hcode Hc Hclk Hp Hr Hv Htc
  iintro Hc Hclk Hp Hr Hv Htc
  ihave Hr := outRegs_land hart f $$ Hr
  iapply HΦ $$ [Hc Hclk Hp HT Htlb Hr] [Hv Htc Hrest] Hunused
  · iframe Hc Hclk Hp HT Htlb Hr
  iframe Hv Htc Hrest

theorem memory (img : Image) (h : img.FdtLayout) (data : Fdt.Header)
    (σ : MState) (hb : bootFacts (boot img data) σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      |==> (img.fdtMemory data ∗ words pc program ∗ Sbi.fallbackAt vector ∗
        (boot img data).pool free.free) := by
  have hl := loaded img h.fits (img.withDtb_loaded h.fits data)
  have hi := img.init_fdtMemory (GF := GF) h hl σ hb
  simp only [dtb_byte, Image.withDtb_byte] at hi
  unfold boot free
  iintro H
  imod hi $$ H with ⟨Hmem, H⟩
  imod reserve (img.withDtb data) afterFdt $$ H with ⟨Hprog, Hhandler, H⟩
  imodintro
  iframe Hmem Hprog Hhandler H

def state (img : Image) (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  fdtState hart (land f) data ∗ Sbi.fallbackAt vector ∗
    (boot img data).pool free.free ∗ unusedRegs hart f

def fdtPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) hart) (σ.regs hart) ∗ ctxTok hart curCtx ∗
    resumeAt hart (afterService (land (σ.regs hart))) fdtReturn (state img data (σ.regs hart))
    ⊢@{IProp GF} wpLoop hart

theorem fdt (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (data : Fdt.Header) (ha : Fdt.Accepts data)
    (σ : MState) (hb : bootFacts (boot img data) σ) (hs : Seed (σ.regs hart)) :
    fdtPrefix (GF := GF) img data σ := by
  have hr := bootFacts_resetRegsRun hb hart
  have hsbi : Sbi.Service hart ((land (σ.regs hart)) .mtvec) (Sbi.fallbackAt (GF := GF) vector) :=
    Sbi.fallback_service_at hart vector (by decide) (by decide)
  have hp := fdt_block_ready img hc hart (land (σ.regs hart)) hs.handoff hs.ready hs.tc data ha
    (Sbi.fallbackAt vector) hsbi (show BitVec.extractLsb' 0 2 vector = 0#2 by decide)
  unfold Image.fdtBlock resumeAt at hp
  unfold fdtPrefix state resumeAt
  iintro ⟨Hmem, Hreg, HT, HΦ⟩
  iapply wpLoop_bupd
  imod memory img hl data σ hb $$ Hmem with ⟨Hmem, Hprog, Hcode, Hpool⟩
  imodintro
  iapply (handoff _ hs hr)
  iframe Hprog Hreg HT
  iintro Hstart Hmc Hunused
  iapply hp
  iframe Hmem Hstart Hmc Hcode
  iintro Hc Hclk Hp HT ⟨Hout, Hcode⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iframe Hout Hcode Hpool Hunused

theorem witness_fdt (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (g : GState) :
    fdtPrefix (GF := GF) img data (bootWitness (boot img data) g).m :=
  fdt img hc hl data ha _ (bootShape_bootWitness _ g).2.2.1 witness

end M0.Reset
