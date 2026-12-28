import M0.Memory.Regions.Boot

/-! Extend a reset proof by another checked path without rebuilding the
initial-state argument. Previously acquired instruction windows, the
remaining DTB and unallocated RAM are threaded through each stage. -/
namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

structure Extension (img : Image) (ram : FreeRAM) (old more : Switch.Code) : Prop where
  oldCode : codeOK img old = true
  newCode : codeOK img more = true
  layout : img.codeLayout more = true
  coverage : ∃ shared, SharedCode old shared ∧ ∀ a ∈ unread more shared, ram.free a.toNat

theorem Extension.checked {img : Image} {ram : FreeRAM} {old more : Switch.Code}
    (h : Extension img ram old more) : codeOK img (old ++ more) = true := by
  rw [codeOK_append, h.oldCode, h.newCode]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def stageState (img : Image) (data : Fdt.Header) (f : RegFile) (ram : FreeRAM)
    (rows : Switch.Code) (P : IProp GF) (F : IProp GF := postFrame data f) : IProp GF := iprop%
  P ∗ windows img rows ∗
    (block (dtb + BitVec.ofNat 64 M0.bootConfig.dtbBytes) (dtbCapacity - M0.bootConfig.dtbBytes)
      (deviceBytes (boot img data) M0.bootConfig.dtbBytes) ∗ (boot img data).pool ram.free) ∗ F

def stage (img : Image) (data : Fdt.Header) (σ : MState)
    (ram : FreeRAM) (rows : Switch.Code) (pc : Addr) (P : IProp GF)
    (F : IProp GF := postFrame data (σ.regs hart)) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) hart) (σ.regs hart) ∗ ctxTok hart curCtx ∗
    resumeAt hart (afterService (land (σ.regs hart))) pc
      (stageState img data (σ.regs hart) ram rows P F)
    ⊢@{IProp GF} wpLoop hart

theorem stage.withFrame {img : Image} {data : Fdt.Header} {σ : MState}
    {ram : FreeRAM} {old more : Switch.Code} {pc pf : Addr} {P Q F G : IProp GF}
    (prev : stage img data σ ram old pc P F)
    (hfit : img.fits = true) (hs : Seed (σ.regs hart))
    (hx : Extension img ram old more)
    (hop : ∀ {c : MConf}, Config (GF := GF) c → path hart c pc
      iprop(P ∗ F) (old ++ more) pf
      iprop(Q ∗ G)) :
    stage img data σ (ram.takeRows more) (old ++ more) pf Q G := by
  have hk : Config (GF := GF) (afterService (land (σ.regs hart))) :=
    Sbi.post_config hs.handoff.enabled hs.ready _
  obtain ⟨shared, ho, hf⟩ := hx.coverage
  have fresh := img.extendCode (GF := GF) (post_loaded img hfit data) old more shared hx.layout ho hf
  have he := hop hk img hx.checked
  unfold stage at prev ⊢
  unfold resumeAt stageState at prev ⊢
  unfold resumeAt at he
  rw [show (ram.takeRows more).free = afterRows ram.free more by rfl]
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iintro Hc Hclk Hp Ht ⟨HP, #Hold, ⟨Hd, Hpool⟩, Hframe⟩
  iapply wpLoop_bupd
  imod fresh $$ [Hpool] with ⟨Hnew, Hpool⟩
  · iframe Hold Hpool
  imodintro
  icases (keep_windows img old more) $$ [Hnew] with #Hw
  · iframe Hold Hnew
  iapply he
  iframe Hw Hc Hclk Hp Ht HP Hframe
  iintro Hc Hclk Hp Ht ⟨HQ, Hframe⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  iframe HQ Hw Hd Hpool Hframe

theorem stage.next {img : Image} {data : Fdt.Header} {σ : MState}
    {ram : FreeRAM} {old more : Switch.Code} {pc pf : Addr} {P Q F : IProp GF}
    (prev : stage img data σ ram old pc P F)
    (hfit : img.fits = true) (hs : Seed (σ.regs hart))
    (hx : Extension img ram old more)
    (hop : ∀ {c : MConf}, Config (GF := GF) c → path hart c pc P (old ++ more) pf Q) :
    stage img data σ (ram.takeRows more) (old ++ more) pf Q F := by
  exact prev.withFrame hfit hs hx (fun hc => (hop hc).frame _)

end M0.Reset
