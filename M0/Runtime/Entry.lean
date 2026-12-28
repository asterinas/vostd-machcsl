import M0.Runtime.Loaded
import M0.Memory.Init.InitMemBss
import M0.Memory.Init.InitMemRegs

/-! The assembly prefix of the linked kernel for an arbitrary firmware
handoff. The boot hart is selected by logical index in the supplied DTB.
The memory and register resources describe the same board. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

variable [platform : Board]

/-- Binary and placement obligations up to the first Rust instruction. -/
structure Assembly (img : Image) : Prop where
  entry : img.entry = Bare.entryPC.toNat
  bare : Bare.matchesELF img Bare.entryPC Bare.prefixRows = true
  switch : Switch.codeOK img Switch.rows = true
  identity : img.pte [] KA.rootPageTable = bootLeaf 0
  high : img.word highPA.toNat = highRow.word
  bss : codeOK img Bss.rows = true
  layout : img.layoutOK = true
  bssLayout : img.bssLayoutOK = true
  linear : img.pte [] (KA.rootPageTable + 0x800) = bootLeaf 0

namespace Input
variable {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)
  (k : Fin i.config.harts) (f : RegFile)

def Handoff : Prop := HandoffAt f (bootHid (i.hart k)) pa

/-- The boot ABI supplies the hardware ID, including for sparse IDs.
Both arguments survive the switch and the BSS loop. -/
theorem rustArgs (h : i.Handoff k f) :
    let r := Bss.rustRegs (handoffRegs f)
    (r.get 10).toNat = i.resources.ids.get k ∧ r.get 11 = pa := by
  obtain ⟨_, _, _, _, ha, hb, _⟩ := h
  change (f .x10).toNat = _ ∧ f .x11 = _
  rw [ha, platform.compatible.toValid.hid]
  exact ⟨rfl, hb⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Keep the residual physical memory, the trap registers and every
register outside the path. The zeroed BSS is returned with ownership. -/
def rustState (rest : IProp GF) : IProp GF := iprop%
  gprFile (i.hart k) (Bss.rustRegs (handoffRegs f)) ∗
  spareMemory ∗ rest

def saved (f : RegFile) : IProp GF := iprop%
  mTrapCells (i.hart k) (f .mtvec) (f .tcontrol) (f .mcause) (f .mtval) (f .mtval2) (f .mtinst) ∗
  unusedRegs (i.hart k) f

def handoffRest (real : BootImage) : IProp GF := iprop%
  real.pool bssSpare ∗ i.saved k f

def assemblyPrefix (real : BootImage) (σ : MState) : Prop :=
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) (i.hart k)) f ∗ ctxTok (i.hart k) curCtx ∗
    resumeAt (i.hart k) (bootConfS f) Bss.rustPC (i.rustState k f (i.handoffRest k f real))
    ⊢ wpLoop (GF := GF) (i.hart k)

/-- Execute the ELF from the supervisor entry. The caller can keep
any disjoint resources, including firmware code, for its continuation. -/
theorem toRust [BootWindow] (h : i.Handoff k f) (img : Image) (hc : Assembly img)
    (rest : IProp GF) :
    img.bootMemory ∗ windows img Bss.rows ∗ Bss.region Bss.startPA img.boot.byte Bss.size ∗
    bytesPointsTo (KA.rootPageTable + 0x800) 8 (DFrac.own 1) (bootLeaf 0) ∗
    startCells (i.hart k) f ∗ rest ∗
    resumeAt (i.hart k) (bootConfS f) Bss.rustPC (i.rustState k f rest)
    ⊢ wpLoop (GF := GF) (i.hart k) := by
  let cpu := i.hart k
  have h1 := boot_block (GF := GF) img cpu f h hc.bare hc.switch hc.identity hc.high
  have hcfg := HandoffAt.enabled (GF := GF) h
  have h2 := Bss.toRust cpu hcfg (handoffRegs f) img.boot.byte img hc.bss
  unfold Image.bootBlock afterBoot at h1
  unfold resumeAt at h2 ⊢
  unfold bootConfS at h2 ⊢
  iintro ⟨Hboot, Hb, Hdata, Hl, Hstart, Hrest, HΦ⟩
  unfold startCells
  icases Hstart with ⟨Hc, Hclk, Hp, HT, Htlb, Hr⟩
  iapply h1
  iframe Hboot Hc Hclk Hp HT Htlb Hr
  iintro Hc Hclk Hp Hh Hr Hsp Hlow
  ihave HT := fromHigh cpu $$ [Hh Hl]
  · iframe Hh Hl
  iapply h2
  iframe Hb Hc Hclk Hp HT Hr Hdata
  iintro Hc Hclk Hp HT ⟨Hr, Hz⟩
  iapply HΦ $$ Hc Hclk Hp HT
  unfold rustState spareMemory
  iframe Hr Hz Hsp Hlow Hrest

/-- Start at the firmware handoff with the loaded RAM image. The
firmware must preserve that memory and establish the given registers. -/
theorem assembly [BootWindow] (h : i.Handoff k f)
    (img : Image) (hc : Assembly img) (fits : img.fits i.config = true)
    (firmware : BootImage) (σ : MState) (hb : bootFacts (i.initial img firmware) σ) :
    i.assemblyPrefix (GF := GF) k f (i.initial img firmware) σ := by
  let cpu := i.hart k
  have hm := img.init_bssMemory (GF := GF) hc.layout hc.bssLayout hc.linear
    (i.loaded img firmware fits) σ hb
  have hr := init_startCells (GF := GF) cpu f h
  have hp := i.toRust (GF := GF) k f h img hc (i.handoffRest k f (i.initial img firmware))
  unfold assemblyPrefix
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply wpLoop_bupd
  imod hm $$ Hm with ⟨Hboot, Hb, Hdata, Hl, Hpool⟩
  imod hr $$ [Hr HT] with ⟨Hstart, Htrap, Hunused⟩
  · iframe Hr HT
  imodintro
  iapply hp
  iframe Hboot Hb Hdata Hl Hstart HΦ
  unfold handoffRest saved
  iframe Hpool Htrap Hunused

end Input
end M0.Runtime
