import M0.DeviceTree.Arguments.Args
import M0.DeviceTree.Arguments.ArgsMemory

/-! From the same reset witness to the first call of parse_memory_regions,
including both device-tree searches and the branch on the initramfs tag. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust M0.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def regionState (img : Image) (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  Regions.initial hart (roBytes img) (fun i => data (40 + i)) ∗
    windows img (chosenRows ++ additional) ∗ argsRest img data ∗ windows img PostFdt.rows ∗ postFrame data f

def regionPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) hart) (σ.regs hart) ∗ ctxTok hart curCtx ∗
    resumeAt hart (afterService (land (σ.regs hart))) Regions.entry
      (regionState img data (σ.regs hart))
    ⊢@{IProp GF} wpLoop hart

theorem args_continue (img : Image) (hfit : img.fits = true)
    (data : Fdt.Header) (h : ArgsInput img data) (f : RegFile) (hs : Seed f) :
    resumeAt hart (afterService (land f)) Regions.entry (regionState img data f) ⊢@{IProp GF}
      resumeAt hart (afterService (land f)) chosenReturn (chosenState img data f) := by
  have hk : Config (GF := GF) (afterService (land f)) :=
    Sbi.post_config hs.handoff.enabled hs.ready _
  have hop := (Args.path hart hk (roBytes img) (fun i => data (40 + i)) h.args).append
    (Regions.call hart hk _ _)
  rw [List.append_assoc, ← show additional = Args.extraRows ++ Regions.rows by rfl] at hop
  have he := hop img (by rw [codeOK_append, h.code, h.extraCode])
  unfold resumeAt at he
  unfold resumeAt chosenState regionState
  iintro HΦ Hc Hclk Hp HT ⟨Hresult, Hprev, Hpool, Hframe⟩
  iapply wpLoop_bupd
  imod args_memory img data hfit h $$ [Hprev Hpool] with ⟨Hw, Hrest⟩
  · iframe Hprev Hpool
  imodintro
  icases Hw with #Hcode
  iapply he
  iframe Hcode Hc Hclk Hp HT Hresult
  iintro Hc Hclk Hp HT Hresult
  iapply HΦ $$ Hc Hclk Hp HT
  iframe Hresult Hcode Hrest Hframe

theorem witness_regions (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : ArgsInput img data) (g : GState) :
    regionPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_chosen (GF := GF) img hc hl hcode hlayout data ha h.toChosenInput g
  unfold chosenPrefix at hp
  unfold regionPrefix
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply hp
  iframe Hm Hr HT
  iapply (args_continue img hl.fits data h ((bootWitness (boot img data) g).m.regs hart) witness)
  iexact HΦ

end M0.Reset
