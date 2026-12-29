import M0.DeviceTree.Arguments.ChosenMemory
import M0.Boot.PostFdt.PostFdtBoot

/-! A continuous WP proof from the CPU 0 reset witness through the return
of Fdt::chosen. The DTB supplied to the machine is the same one whose
bytes the parser certificate checks. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust M0.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def chosenState (img : Image) (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  chosenResult hart (roBytes img) (fun i => data (40 + i)) ∗
    windows img chosenRows ∗ rest img data ∗ windows img PostFdt.rows ∗ postFrame data f

def chosenPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) hart) (σ.regs hart) ∗ ctxTok hart curCtx ∗
    resumeAt hart (afterService (land (σ.regs hart))) chosenReturn
      (chosenState img data (σ.regs hart))
    ⊢@{IProp GF} wpLoop hart

theorem chosen_continue (img : Image) (hfit : img.fits = true)
    (data : Fdt.Header) (h : ChosenInput img data) (f : RegFile) (hs : Seed f) :
    resumeAt hart (afterService (land f)) chosenReturn (chosenState img data f) ⊢@{IProp GF}
      resumeAt hart (afterService (land f)) (rv_pc% KA.infoSlow [49]) (postState img data f) := by
  have hk : Config (GF := GF) (afterService (land f)) :=
    Sbi.post_config hs.handoff.enabled hs.ready _
  unfold resumeAt postState chosenState
  iintro HΦ Hc Hclk Hp HT H
  icases H with ⟨%r, %hr, Hr, Hg, Ho, Hpool, Hframe⟩
  iapply wpLoop_bupd
  imod chosen_memory img data hfit h $$ Hpool with ⟨Hw, Hs, Hro, Hd, Hrest⟩
  imodintro
  icases Hw with #Hcode
  have hx := chosenFromCaller hart hk r (stackBytes img) (roBytes img)
    (fun i => data (40 + i)) data hr h.input h.header img h.code
  unfold resumeAt callerState callerPC at hx
  rw [show globalWords data = record data by rfl] at hx
  iapply hx
  iframe Hcode Hc Hclk Hp HT Hr Hg Ho Hs Hro Hd
  iintro Hc Hclk Hp HT Hresult
  iapply HΦ $$ Hc Hclk Hp HT
  iframe Hresult Hcode Hrest Hframe

theorem chosen (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : ChosenInput img data)
    (σ : MState) (hb : bootFacts (boot img data) σ) (hs : Seed (σ.regs hart)) :
    chosenPrefix (GF := GF) img data σ := by
  have hp := post (GF := GF) img hc hl hcode hlayout data ha σ hb hs
  unfold postPrefix at hp
  unfold chosenPrefix
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply hp
  iframe Hm Hr HT
  iapply (chosen_continue img hl.fits data h _ hs)
  iexact HΦ

theorem witness_chosen (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : ChosenInput img data) (g : GState) :
    chosenPrefix (GF := GF) img data (bootWitness (boot img data) g).m :=
  chosen img hc hl hcode hlayout data ha h _ (bootShape_bootWitness _ g).2.2.1 witness

end M0.Reset
