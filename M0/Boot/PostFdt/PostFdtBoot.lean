import M0.Boot.PostFdt.PostFdt
import M0.Boot.Firmware.Reset
import M0.Memory.Init.InitMemPostFdt
import M0.Memory.Init.InitMemZero

/-! From the CPU 0 reset witness to the EarlyBootInfo builder. All
slots for the two Once initializers come from the same physical RAM
as the FDT constructor, including the zeroed BSS produced at startup. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust
open M0.Rust.PostFdt

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def postPCs : List PAddr := fdtPCs ++ PostFdt.rows.map Prod.fst

theorem post_count : postPCs.length = 438 ∧ postPCs.Nodup := by decide +kernel

def record (data : Fdt.Header) : WordArray :=
  packed (BitVec.setWidth 64 (Fdt.word data 1)) (Fdt.word data)

theorem post_loaded (img : Image) (h : img.fits = true) (data : Fdt.Header) :
    img.Loaded (boot img data) :=
  loaded img h (img.withDtb_loaded h data)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- All resources not needed to enter the device-tree parser. The
saved register arrays include both return addresses. -/
def postFrame (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  ∃ r, ⌜Sbi.Live r⌝ ∗ Fdt.headerBytes data ∗
    Fdt.resultPacked dtbVA (BitVec.setWidth 64 (Fdt.word data 1)) (Fdt.word data) ∗
    PostFdt.words copyPA 7 (record data) ∗
    PostFdt.words savePA 9 (saved (Fdt.returnRegs (fdtRegs r) data)) ∗
    PostFdt.words (savePA + 72) 2 (outer (Fdt.returnRegs (fdtRegs r) data)) ∗
    status earlyPA 1 ∗ Bss.afterGlobals ∗ hartSlot 0 ∗ Rust.stack (land f .x1) dtb ∗
    Rust.port 2 ∗ Bare.cells Bare.after spareStores ∗
    bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) ∗
    Sbi.trap hart (land f .mtvec) ∗ Sbi.fallbackAt vector ∗ unusedRegs hart f

def postState (img : Image) (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  ∃ r, ⌜Early.ready r ∧ bootGP r⌝ ∗ gprFile hart r ∗ PostFdt.words globalPA 7 (record data) ∗
    status oncePA 2 ∗ (boot img data).pool free.takePostFdt.free ∗ windows img PostFdt.rows ∗ postFrame data f

def postPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) hart) (σ.regs hart) ∗ ctxTok hart curCtx ∗
    resumeAt hart (afterService (land (σ.regs hart))) (rv_pc% KA.infoSlow [49])
      (postState img data (σ.regs hart))
    ⊢@{IProp GF} wpLoop hart

theorem post_continue (img : Image) (hfit : img.fits = true)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (f : RegFile) (hs : Seed f) :
    resumeAt hart (afterService (land f)) (rv_pc% KA.infoSlow [49]) (postState img data f) ⊢@{IProp GF}
      resumeAt hart (afterService (land f)) fdtReturn (state img data f) := by
  have hk : Config (GF := GF) (afterService (land f)) :=
    Sbi.post_config hs.handoff.enabled hs.ready _
  have hmem := img.reserve_postFdt_from (GF := GF) (post_loaded img hfit data) hlayout free
  unfold state fdtState spareMemory resumeAt
  iintro HΦ Hc Hclk Hp HT ⟨Hfd, Hhandler, Hpool, Hunused⟩
  icases Hfd with ⟨%r, %hlive, Hr, Hheader, Hspill, Hres, Hhart, Hstack, Hport,
    ⟨Hbss, Hbare, Hleaf⟩, Htrap⟩
  iapply wpLoop_bupd
  imod hmem $$ Hpool with ⟨#Hcode, Hcopy, Hsave, Hpool⟩
  imodintro
  icases Bss.split_globals $$ Hbss with ⟨Hglobal, Honce, Hearly, Hbss⟩
  let q := Fdt.returnRegs (fdtRegs r) data
  let len := BitVec.setWidth 64 (Fdt.word data 1)
  let cs := fun i => img.pte [] (copyPA + BitVec.ofNat 64 (8 * i))
  let ss := fun i => img.pte [] (savePA + BitVec.ofNat 64 (8 * i))
  have hp := postPath dtb (by decide) hart _ hk q (Fdt.return_sp _ _) len (Fdt.word data) cs ss (fun _ => 0)
    ((fdtRegs r).get 8) ((fdtRegs r).get 9) (land f .x1) img hcode
  rw [show linearVA dtb = dtbVA by rfl] at hp
  unfold resumeAt at hp
  iapply hp
  iframe Hcode Hc Hclk Hp HT Hr Hres Hcopy Hsave Hglobal Honce Hearly Hspill Hstack
  iintro Hc Hclk Hp HT ⟨Hr, Hres, Hcopy, Hsave, Hglobal, Honce, Hearly, Houter, Hstack⟩
  iapply HΦ $$ Hc Hclk Hp HT
  unfold postState record packed
  iexists (exitRegs dtb q (Fdt.packAt dtbVA len (Fdt.word data)))
  iframe Hr Hglobal Honce Hpool Hcode
  isplit
  · ipureintro
    exact ⟨exitReady dtb _ _, hlive.2.2⟩
  unfold postFrame record packed
  iexists r
  iframe Hheader Hres Hcopy Hsave Houter Hearly Hbss Hhart Hstack Hport Hbare Hleaf Htrap
    Hhandler Hunused
  ipureintro
  exact hlive

theorem post (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data)
    (σ : MState) (hb : bootFacts (boot img data) σ) (hs : Seed (σ.regs hart)) :
    postPrefix (GF := GF) img data σ := by
  have h := fdt (GF := GF) img hc hl data ha σ hb hs
  unfold postPrefix
  unfold fdtPrefix at h
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply h
  iframe Hm Hr HT
  iapply (post_continue img hl.fits hcode hlayout data _ hs)
  iexact HΦ

theorem witness_post (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (g : GState) :
    postPrefix (GF := GF) img data (bootWitness (boot img data) g).m :=
  post img hc hl hcode hlayout data ha _ (bootShape_bootWitness _ g).2.2.1 witness

end M0.Reset
