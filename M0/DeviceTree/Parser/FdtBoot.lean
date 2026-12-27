import M0.DeviceTree.Parser.FdtProof
import M0.Memory.Init.InitMemFallback

/-! Initial ownership for the complete path to the FDT constructor's
return. Code and data are extracted from a single physical memory.
The caller retains the unused RAM and the service resources. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

structure Image.FdtLayout (img : Image) : Prop where
  fits : img.fits = true
  layout : img.layoutOK = true
  bss : img.bssLayoutOK = true
  linear : img.pte [] (KA.rootPageTable + 0x800) = bootLeaf 0
  rust : img.rustLayoutOK = true
  sbi : img.sbiLayoutOK = true
  fdt : img.fdtLayoutOK = true

def Image.fallbackBoot (img : Image) (data : Fdt.Header) : BootImage :=
  Sbi.withFallback (img.withDtb data)

def fdtFree := afterFdt.takeRange 0x80000000 20

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Image.init_fdtMemory (img : Image) (h : img.FdtLayout) {real : BootImage}
    (hl : img.Loaded real) (σ : MState) (hb : bootFacts real σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      |==> (img.fdtMemory (fun i => real.byte (dtb.toNat + i)) ∗ real.pool afterFdt.free) := by
  unfold fdtMemory consoleMemory
  iintro H
  imod img.init_bssMemory h.layout h.bss h.linear hl σ hb $$ H with ⟨H0, H1, H2, H3, H⟩
  imod img.reserve_rust hl h.rust $$ H with ⟨H4, H5, H6, H⟩
  imod img.reserve_sbi hl h.sbi $$ H with ⟨H7, H8, H9, H⟩
  imod img.reserve_fdt hl h.fdt $$ H with ⟨H10, H11, H12, H13, H⟩
  imodintro
  iframe H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H

theorem Image.init_fallback (img : Image) (h : img.FdtLayout) (data : Fdt.Header)
    (σ : MState) (hb : bootFacts (img.fallbackBoot data) σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ⊢@{IProp GF}
      |==> (img.fdtMemory data ∗ Sbi.fallbackCode ∗ (img.fallbackBoot data).pool fdtFree.free) := by
  have hl := Sbi.withFallback_loaded img h.fits (img.withDtb_loaded h.fits data)
  have hinit := img.init_fdtMemory (GF := GF) h hl σ hb
  simp only [Sbi.withFallback_dtb, Image.withDtb_byte] at hinit
  unfold fallbackBoot fdtFree Sbi.fallbackCode
  iintro H
  imod hinit $$ H with ⟨Hmem, H⟩
  imod Sbi.reserve_fallback (img.withDtb data) afterFdt $$ H with ⟨Hcode, H⟩
  imodintro
  iframe Hmem Hcode H

def Image.afterFdtState (img : Image) (cpu : CPU) (f : RegFile)
    (data : Fdt.Header) : IProp GF := iprop%
  fdtState cpu f data ∗ Sbi.fallbackCode ∗ (img.fallbackBoot data).pool fdtFree.free

/-- `bootFacts` supplies RAM. The register and context resources are
for the firmware handoff, after reset and PMP setup. -/
def Image.fallbackBlock (img : Image) (cpu : CPU) (f : RegFile) (data : Fdt.Header)
    (σ : MState) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗ startCells cpu f ∗
    Sbi.machineCells cpu f ∗
    resumeAt cpu (afterService f) fdtReturn (img.afterFdtState cpu f data)
    ⊢ wpLoop (GF := GF) cpu

theorem fallback_block (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout) (cpu : CPU)
    (f : RegFile) (h : HandoffReady f) (hx : Sbi.Extra f) (data : Fdt.Header)
    (ha : Fdt.Accepts data) (σ : MState) (hb : bootFacts (img.fallbackBoot data) σ) :
    img.fallbackBlock (GF := GF) cpu (Sbi.install f Sbi.vector) data σ := by
  let f' := Sbi.install f Sbi.vector
  have hs : Sbi.Service cpu (f' .mtvec) (Sbi.fallbackCode (GF := GF)) := Sbi.fallback_service cpu
  have hp := fdt_block img hc cpu f' (Sbi.installed h _) (Sbi.extra_installed hx _) data ha
    Sbi.fallbackCode hs (show BitVec.extractLsb' 0 2 Sbi.vector = 0#2 by decide +kernel)
  unfold Image.fdtBlock resumeAt at hp
  unfold Image.fallbackBlock resumeAt Image.afterFdtState
  iintro ⟨Hmem, Hstart, Hmc, HΦ⟩
  iapply wpLoop_bupd
  imod img.init_fallback hl data σ hb $$ Hmem with ⟨Hmem, Hcode, Hpool⟩
  imodintro
  iapply hp
  iframe Hmem Hstart Hmc Hcode
  iintro Hc Hclk Hp HT ⟨Hout, Hcode⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iframe Hout Hcode Hpool

end M0
