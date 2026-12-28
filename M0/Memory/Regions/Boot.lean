import M0.Memory.Regions.Memory

/-! Continuous reset proof up to the return from Memory::regions. -/
namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def iteratorRows := Search.availableRows ++ PostFdt.rows

def iteratorState (img : Image) (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  Search.found hart (roBytes img) (fun i => data (40 + i)) ∗
    windows img iteratorRows ∗ searchRest img data ∗ postFrame data f

def iteratorPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) hart) (σ.regs hart) ∗ ctxTok hart curCtx ∗
    resumeAt hart (afterService (land (σ.regs hart))) Search.iteratorPC
      (iteratorState img data (σ.regs hart))
    ⊢@{IProp GF} wpLoop hart

theorem search_continue (img : Image) (hfit : img.fits = true)
    (data : Fdt.Header) (h : SearchInput img data) (f : RegFile) (hs : Seed f) :
    resumeAt hart (afterService (land f)) Search.iteratorPC (iteratorState img data f) ⊢@{IProp GF}
      resumeAt hart (afterService (land f)) Regions.entry (regionState img data f) := by
  have hk : Config (GF := GF) (afterService (land f)) :=
    Sbi.post_config hs.handoff.enabled hs.ready _
  have first := initPath hart hk (deepBytes img) (roBytes img) (fun i => data (40 + i))
  have hsub : ∀ x ∈ initRows, x ∈ Search.availableRows :=
    fun _ hx => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
  have hop := (path_subset first hsub).reuse (Search.searchPath hart hk _ _ h.search)
  have he := hop img (searchOK img data h)
  have hm := search_memory (GF := GF) img data hfit h
  unfold priorRows at hm
  unfold resumeAt at he
  unfold resumeAt regionState iteratorState
  iintro HΦ Hc Hclk Hp HT ⟨Hresult, Hprev, Hpool, Hpost, Hframe⟩
  iapply wpLoop_bupd
  imod hm $$ [Hprev Hpool] with ⟨Hw, Hl, Hrest⟩
  · iframe Hprev Hpool
  imodintro
  icases Hw with #Hcode
  iapply he
  iframe Hcode Hc Hclk Hp HT Hresult Hl
  iintro Hc Hclk Hp HT Hresult
  iapply HΦ $$ Hc Hclk Hp HT
  iframe Hresult Hrest Hframe
  unfold iteratorRows
  iapply keep_windows img Search.availableRows PostFdt.rows
  iframe Hcode Hpost

theorem witness_iterator (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : SearchInput img data) (g : GState) :
    iteratorPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_regions (GF := GF) img hc hl hcode hlayout data ha h.toArgsInput g
  unfold regionPrefix at hp
  unfold iteratorPrefix
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply hp
  iframe Hm Hr HT
  iapply (search_continue img hl.fits data h ((bootWitness (boot img data) g).m.regs hart) witness)
  iexact HΦ

end M0.Reset
