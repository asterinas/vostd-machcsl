import M0.Runtime.Init.KernelInit.Execute

/-! From the reset witness to the ISA-extension Once, retaining the
published global memory table as well as the full exclusive stack. -/
namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

open M0.Rust.PostFdt

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def earlyObject : IProp GF := iprop%
  ∃ vs, ⌜Normalize.describes vs⌝ ∗ block (KA.highPA KA.earlyInfo) Copy.infoSize vs ∗ status earlyPA 2

def lowerStack : IProp GF := iprop%
  ∃ (save up gap bufBytes dst xs low src : Bytes),
    Normalize.Restore.ownsFrames save up ∗
    block Search.gapPA 0xf0 gap ∗ block (phys Normalize.buf) 0x3000 bufBytes ∗
    block (phys destination) 0x3000 dst ∗ block (phys Normalize.tmp) 0x3008 xs ∗
    block deep 0xcb0 low ∗ block (phys source) 0x3000 src

def initRest (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  ∃ r, ⌜Sbi.Live r⌝ ∗ Fdt.headerBytes data ∗
    Fdt.resultPacked dtbVA (BitVec.setWidth 64 (Fdt.word data 1)) (Fdt.word data) ∗
    PostFdt.words copyPA 7 (record data) ∗ hartSlot 0 ∗ Rust.stack (land f .x1) dtb ∗
    Rust.port 2 ∗ Bare.cells Bare.after spareStores ∗
    bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) ∗
    Sbi.trap hart (land f .mtvec) ∗ Sbi.fallbackAt vector ∗ unusedRegs hart f

def isaFrame (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  earlyObject ∗ lowerStack ∗ KernelInit.afterFlags ∗ initRest data f

theorem beginInit (data : Fdt.Header) (f : RegFile) {c : MConf}
    (hc : Config (GF := GF) c) (ro dt : Bytes)
    (hi : KernelInit.Cpus.inputOK ro dt = true) (hj : KernelInit.Isa.inputOK ro dt = true)
    (P : Addr → Bool) :
    path (GF := GF) hart c Publish.caller
      iprop(((published P hart ∗ Normalize.retired) ∗ Normalize.spare ro dt) ∗ publishedFrame data f)
      KernelInit.allRows KernelInit.Isa.acquirePC
      iprop(KernelInit.done P hart ro dt ∗ isaFrame data f) := by
  intro img ho
  unfold resumeAt published Publish.memory Normalize.retired Normalize.spare publishedFrame
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨⟨Hpub,Hret⟩,Hfree⟩,HF⟩,HΦ⟩
  icases Hpub with ⟨%r,%vs,%hr,Hr,⟨Hx,Hy⟩,Hflag⟩
  icases Hret with ⟨%save,%up,%gap,%bufBytes,%dst,%xs,Hsaved,Htail,Hgap,Hbuf,Hdst,Hxs⟩
  icases Hfree with ⟨%low,%src,Hlow,Hsrc,Hshared⟩
  icases HF with ⟨%q,%hq,Hheader,Hobj,Hcopy,Hframes,Hbss,Hhart,Hstack,Hport,
    Hspare,Hroot,Htrap,Hfallback,Hunused⟩
  icases KernelInit.extract_flags $$ Hbss with ⟨Hflags,Hbss⟩
  let v := Fdt.returnRegs (fdtRegs q) data
  have he := KernelInit.execute hart hc r hr.2.1 vs up (saved v) (outer v) ro dt hi hj P hr.2.2.2 img ho
  unfold resumeAt KernelInit.available KernelInit.floor at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hr Hx Htail Hframes Hshared Hflags
  iintro Hc Hclk Hp Ht H
  iapply HΦ $$ Hc Hclk Hp Ht
  unfold isaFrame
  iframe H Hbss
  isplitl [Hy Hflag]
  · unfold earlyObject
    iexists vs
    iframe Hy Hflag
    ipureintro
    exact hr.2.2.1
  isplitl [Hsaved Hgap Hbuf Hdst Hxs Hlow Hsrc]
  · unfold lowerStack
    iexists save,up,gap,bufBytes,dst,xs,low,src
    iframe Hsaved Hgap Hbuf Hdst Hxs Hlow Hsrc
  unfold initRest
  iexists q
  iframe Hheader Hobj Hcopy Hhart Hstack Hport Hspare Hroot Htrap Hfallback Hunused
  ipureintro
  exact hq

def isaPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterIsa KernelInit.allRows KernelInit.Isa.acquirePC
    (KernelInit.done (GF := GF) primaryGP hart (roBytes img) (fun i => data (40 + i))) (isaFrame data (σ.regs hart))

theorem witness_isa (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : IsaInput img data) (g : GState) :
    isaPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_published (GF := GF) img hc hl hcode hlayout data ha h.toPublishedInput g
  unfold publishedPrefix at hp
  refine hp.withFrame hl.fits witness h.extension ?_
  intro c hk
  exact beginInit data _ hk _ _ h.cpu h.ext primaryGP

end M0.Reset
