import M0.Regions.Normalize

/-! The EarlyBootInfo object is published in the original BSS. Retain
both copies of the encoded region table and the completed Once flag.
All instruction fetches, including a shared halfword at the epilogue,
come from the same image as the reset proof. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

namespace Publish

def extraRows := code prepare ++ code release ++ pop
def allRows := Normalize.allRows ++ extraRows

theorem covered : ∀ x ∈ rows, x ∈ allRows := by
  intro x hx
  simp only [rows, List.mem_append] at hx
  simp only [allRows, extraRows, List.mem_append]
  rcases hx with ((h | h) | h) | h
  · exact .inr (.inl (.inl h))
  · exact .inl (List.mem_append.mpr (.inl (Normalize.copyCovered x h)))
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr h)

end Publish

def publishedPCs := normalizedPCs ++ Publish.extraRows.map Prod.fst

theorem published_count : publishedPCs.length = 2724 ∧ publishedPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset
open M0.Rust.PostFdt

def publishedPairs := [(phys KA.infoSlow, phys KA.infoSlow)]

theorem published_shared : SharedCode Normalize.allRows (overlapBytes publishedPairs) :=
  overlap_known _ _ (by decide +kernel)

theorem publish_free : ∀ a ∈ unread Publish.extraRows (overlapBytes publishedPairs),
    afterNormalized.free a.toNat :=
  afterNormalized.freshBytes [(phys KA.infoSlow + 0x148, 0x64),
    (phys KA.infoOnce + 0x26, 0xa)] _ _ (by decide +kernel) (by decide +kernel)

structure PublishedInput (img : Image) (data : Fdt.Header) : Prop extends NormalizedInput img data where
  onceCode : codeOK img Publish.extraRows = true
  onceLayout : img.codeLayout Publish.extraRows = true

theorem PublishedInput.extension {img : Image} {data : Fdt.Header} (h : PublishedInput img data) :
    Extension img afterNormalized Normalize.allRows Publish.extraRows :=
  ⟨h.toNormalizedInput.extension.checked, h.onceCode, h.onceLayout,
    ⟨_, published_shared, publish_free⟩⟩

def afterPublished := afterNormalized.takeRows Publish.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Keep a caller-selected predicate on the live CPU-local base. -/
def parsedWith (P : Addr → Bool) (cpu : CPU) : IProp GF := iprop%
  ∃ (r : RegMap) (vs : Bytes), ⌜Publish.ready r ∧ Normalize.describes vs ∧ P (r.get 3) = true⌝ ∗
    gprFile cpu r ∗ block Normalize.infoBase Copy.infoSize vs

def published (P : Addr → Bool) (cpu : CPU) : IProp GF := iprop%
  ∃ (r : RegMap) (vs : Bytes),
    ⌜r.get 10 = Copy.infoDst ∧ r.get 2 = Rust.stackVA ∧ Normalize.describes vs ∧ P (r.get 3) = true⌝ ∗
    gprFile cpu r ∗ Publish.memory vs vs ∗ status earlyPA 2

def publishedFrame (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  ∃ r, ⌜Sbi.Live r⌝ ∗ Fdt.headerBytes data ∗
    Fdt.resultPacked dtbVA (BitVec.setWidth 64 (Fdt.word data 1)) (Fdt.word data) ∗
    PostFdt.words copyPA 7 (record data) ∗
    Publish.frames (saved (Fdt.returnRegs (fdtRegs r) data)) (outer (Fdt.returnRegs (fdtRegs r) data)) ∗
    Bss.afterInfo ∗ hartSlot 0 ∗ Rust.stack (land f .x1) dtb ∗
    Rust.port 2 ∗ Bare.cells Bare.after spareStores ∗
    bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) ∗
    Sbi.trap hart (land f .mtvec) ∗ Sbi.fallbackAt vector ∗ unusedRegs hart f

theorem publishResult (data : Fdt.Header) (f : RegFile) {c : MConf}
    (hc : Config (GF := GF) c) (ro dt : Bytes) (P : Addr → Bool) :
    path (GF := GF) hart c Publish.start
      iprop(((parsedWith P hart ∗ Normalize.retired) ∗ Normalize.spare ro dt) ∗ postFrame data f)
      Publish.allRows Publish.caller
      iprop(((published P hart ∗ Normalize.retired) ∗ Normalize.spare ro dt) ∗ publishedFrame data f) := by
  intro img ho
  unfold resumeAt parsedWith Normalize.infoBase Copy.infoSize postFrame
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨⟨Hresult,Hret⟩,Hfree⟩,HF⟩,HΦ⟩
  icases Hresult with ⟨%r,%xs,%hr,Hr,Hx⟩
  icases HF with ⟨%q,%hq,Hheader,Hobj,Hcopy,Hsave,Houter,Hst,Hbss,Hhart,Hstack,Hport,
    Hspare,Hroot,Htrap,Hfallback,Hunused⟩
  icases Bss.split_info $$ Hbss with ⟨Hy,Hbss⟩
  let u := Fdt.returnRegs (fdtRegs q) data
  obtain ⟨h8,h7,h1⟩ := saved_links u
  have he := path_subset (Publish.publish hart hc r xs (fun _ => 0) (saved u) (outer u)
    hr.1 h8 h7 h1) Publish.covered img ho
  unfold resumeAt Publish.state Publish.memory Publish.frames at he
  rw [show Publish.outerPA = savePA + 72 by decide +kernel,
    show Copy.infoSize = 0x3070 by rfl] at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hr Hx Hy Hst Hsave Houter
  iintro Hc Hclk Hp Ht ⟨Hr,Hmem,Hst,Hsave,Houter⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  iframe Hret Hfree
  isplitl [Hr Hmem Hst]
  · unfold published
    iexists Publish.out r xs (saved u) (outer u), Publish.fields r xs
    unfold Publish.memory Copy.infoSize
    iframe Hr Hmem Hst
    ipureintro
    have h := Publish.result r xs (saved u) (outer u)
    exact ⟨h.1,h.2.1,Normalize.survives r xs hr.2.1,hr.2.2⟩
  unfold publishedFrame Publish.frames
  rw [show Publish.outerPA = savePA + 72 by decide +kernel]
  iexists q
  iframe Hheader Hobj Hcopy Hsave Houter Hbss Hhart Hstack Hport Hspare Hroot Htrap Hfallback Hunused
  ipureintro
  exact hq

def publishedPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterPublished Publish.allRows Publish.caller
    iprop((published (GF := GF) (fun _ => true) hart ∗ Normalize.retired) ∗
      Normalize.spare (roBytes img) (fun i => data (40 + i))) (publishedFrame data (σ.regs hart))

theorem witness_published (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : PublishedInput img data) (g : GState) :
    publishedPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_normalized (GF := GF) img hc hl hcode hlayout data ha h.toNormalizedInput g
  unfold normalizedPrefix at hp
  refine hp.withFrame hl.fits witness h.extension ?_
  intro c hk
  have hp := publishResult data ((bootWitness (boot img data) g).m.regs hart) hk
    (roBytes img) (fun i => data (40 + i)) (fun _ => true)
  simp only [parsedWith, and_true] at hp
  exact hp

end Reset
end M0
