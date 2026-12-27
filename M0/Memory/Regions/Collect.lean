import M0.Memory.Regions.Reserved
import M0.Memory.Regions.Collect.Path

/-! The first three records from reset, up to the first instruction
of MemoryRegionArray::into_non_overlapping. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def collectPCs := reservedPCs ++ Collect.extraRows.map Prod.fst

theorem collect_count : collectPCs.length = 2368 ∧ collectPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

theorem collect_free : ∀ a ∈ unread Collect.extraRows [], afterReserved.free a.toNat :=
  afterReserved.freshBytes [(phys KA.parse_memory_regions + 0x23c, 0x222)]
    _ _ (by decide +kernel) (by decide +kernel)

structure CollectInput (img : Image) (data : Fdt.Header) : Prop extends ReservedInput img data where
  records : Collect.inputOK (roBytes img) (fun i => data (40 + i)) = true
  recordCode : codeOK img Collect.extraRows = true
  recordLayout : img.codeLayout Collect.extraRows = true

theorem CollectInput.extension {img : Image} {data : Fdt.Header} (h : CollectInput img data) :
    Extension img afterReserved Reserved.allRows Collect.extraRows :=
  ⟨h.toReservedInput.extension.checked, h.recordCode, h.recordLayout,
    ⟨[], (by intro a ha; contradiction), collect_free⟩⟩

def afterCollect := afterReserved.takeRows Collect.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def collectPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterCollect Collect.allRows KA.normalizeRegions
    iprop(Collect.complete (GF := GF) hart (roBytes img) (fun i => data (40 + i)) ∗ Dram.savedStack)

theorem useOffset (data : Fdt.Header) (f : RegFile) {c : MConf}
    (hc : Config (GF := GF) c) (ro dt : Bytes) (hi : Collect.inputOK ro dt = true) :
    path (GF := GF) hart c Reserved.cut9.pc
      iprop((Reserved.result hart ro dt ∗ Dram.savedStack) ∗ postFrame data f)
      Collect.allRows KA.normalizeRegions
      iprop((Collect.complete hart ro dt ∗ Dram.savedStack) ∗ postFrame data f) := by
  intro img ho
  have he := Collect.collect hart hc ro dt hi img ho
  unfold Collect.offsetWord resumeAt at he
  unfold postFrame resumeAt
  simp only [spareStores, Bare.cells, Bare.after]
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, ⟨⟨Hs, Hsaved⟩, HF⟩, HΦ⟩
  icases HF with ⟨%r, %hr, Hheader, Hobj, Hcopy, Hsave, Houter, Hst, Hbss, Hhart, Hstack,
    Hport, ⟨Hoff, Hspare⟩, Hroot, Htrap, Hfallback, Hunused⟩
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs Hoff
  iintro Hc Hclk Hp Ht ⟨Hs, Hoff⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  iframe Hs Hsaved
  iexists r
  iframe Hheader Hobj Hcopy Hsave Houter Hst Hbss Hhart Hstack Hport Hoff Hspare
    Hroot Htrap Hfallback Hunused
  ipureintro
  exact hr

theorem witness_collect (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : CollectInput img data) (g : GState) :
    collectPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_reserved (GF := GF) img hc hl hcode hlayout data ha h.toReservedInput g
  unfold reservedPrefix at hp
  refine hp.withFrame hl.fits witness h.extension ?_
  intro c hk
  exact useOffset data _ hk _ _ h.records

end Reset
end M0
