import M0.DeviceTree.TreeBytes

/-! The FDT constructor as an endpoint for both a supervisor handoff
and a run from reset with a concrete machine-mode handler. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

variable [platform : Board]

theorem Reset.Seed.readyAt {f : RegFile} (h : Reset.Seed f) (hid blob : PAddr) :
    Sbi.Ready (bootConfS (Reset.landAt hid blob f)) := by
  refine ⟨?_, rfl, pmpEnt0Ok_start (f .pmpcfg_n) (f .pmpaddr_n), h.delegate⟩
  change ecallMstatus 0xa00000080 = _
  decide +kernel

namespace Runtime.Input
variable {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- A direct supervisor handoff needs a service contract and a mapped
header. The service obtains its code from the same physical memory.
There are no reset-vector or argument encoding constraints here. -/
theorem fromHandoffToTree [BootWindow] (f : RegFile) (h : i.Handoff k f)
    (hr : Sbi.Ready (bootConfS f)) (ht : f .tcontrol = 0#64)
    (mapped : pa.toNat + 40 ≤ 2^39) (img : Image) (hc : Parser img)
    (fits : img.fits i.config = true) (firmware : BootImage)
    (F : IProp GF) (hs : Sbi.Service (i.hart k) (f .mtvec) F)
    (hd : BitVec.extractLsb' 0 2 (f .mtvec) = 0#2)
    (r : FreeRAM) (mem : ParserMemory (afterConsole r))
    (reserve : (i.initial img firmware).pool afterBss.free ⊢@{IProp GF}
      |==> (F ∗ (i.initial img firmware).pool r.free))
    (σ : MState) (hb : bootFacts (i.initial img firmware) σ)
    (rows : r.rowsOK Rust.entryRows = true := by decide +kernel)
    (slots : (r.takeRows Rust.entryRows).slotsOK Rust.entrySlots = true := by decide +kernel) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) (i.hart k)) f ∗ ctxTok (i.hart k) curCtx ∗
    resumeAt (i.hart k) (afterService f) Rust.fdtReturn
      (i.treeState k f iprop((i.initial img firmware).pool (afterTree (afterConsole r) pa).free ∗
        F ∗ unusedRegs (i.hart k) f))
    ⊢ wpLoop (GF := GF) (i.hart k) := by
  have boot := i.assembly (GF := GF) k f h img hc.toAssembly fits firmware σ hb
  have entry := i.rustToCall k h img hc.toConsole (i.loaded img firmware fits) r
    iprop(F ∗ Sbi.machineCells (i.hart k) f ∗ unusedRegs (i.hart k) f) rows slots
  have tree := i.callToTree k h hr ht (i.reachable mapped) img hc fits firmware F hs hd
    _ mem (unusedRegs (i.hart k) f)
  dsimp only at tree
  rw [show afterBss.free = bssSpare from rfl] at reserve
  unfold assemblyPrefix handoffRest saved at boot
  unfold resumeAt at boot entry
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply boot
  iframe Hm Hr HT
  iintro Hc Hclk Hp HT Hout
  unfold rustState
  icases Hout with ⟨Hr, Hspare, Hpool, Hmc, Hrest⟩
  iapply wpLoop_bupd
  imod reserve $$ Hpool with ⟨HF, Hpool⟩
  imodintro
  ihave Hnext := tree $$ HΦ
  unfold resumeAt
  ihave Hentry := entry $$ Hnext
  iapply Hentry $$ Hc Hclk Hp HT
  unfold rustState Sbi.machineCells
  iframe Hr Hspare Hpool HF Hmc Hrest

variable (a : Reset.Args)

def treePrefix (real : BootImage) (σ : MState) : Prop :=
  let cpu := i.hart k
  let f := σ.regs cpu
  let land := Reset.landAt a.hid a.blob f
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ∗
    resumeAt cpu (afterService land) Rust.fdtReturn
      (i.treeState k land iprop(real.pool (afterTree (afterConsole kernelRAM) pa).free ∗
        Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu f))
    ⊢ wpLoop (GF := GF) cpu

/-- Both the handler and the DTB bytes come from the powered-on memory.
The firmware return convention is proved by executing the handler. -/
theorem fromResetToTree [Reset.StubWindow] (h : i.Stub k a)
    (img : Image) (hc : Parser img) (fits : img.fits i.config = true)
    (firmware : BootImage) (σ : MState)
    (hb : bootFacts (i.initial img (a.overlay firmware)) σ)
    (hs : Reset.Seed (σ.regs (i.hart k))) :
    i.treePrefix (GF := GF) k a (i.initial img (a.overlay firmware)) σ := by
  let cpu := i.hart k
  let f := σ.regs cpu
  let land := Reset.landAt a.hid a.blob f
  have boot := i.fromResetToCall (GF := GF) k a h img hc.toConsole fits firmware σ hb hs
  have service : Sbi.Service cpu (land .mtvec) (Sbi.fallbackAt (GF := GF) Reset.vector) :=
    Sbi.fallback_service_at cpu Reset.vector (Reset.StubWindow.ram (by decide)) (by decide)
  have tree := i.callToTree k (i.handoff k a h hs) (hs.readyAt a.hid a.blob) hs.tc h.reachable img hc fits
    (a.overlay firmware) _ service (by change BitVec.extractLsb' 0 2 Reset.vector = _; decide)
    _ kernelMemory (unusedRegs cpu f)
  dsimp only at tree
  unfold consolePrefix consoleState at boot
  unfold treePrefix
  unfold resumeAt at boot tree ⊢
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply boot
  iframe Hm Hr HT
  iintro Hc Hclk Hp HT Hout
  ihave Hnext := tree $$ HΦ
  iapply Hnext $$ Hc Hclk Hp HT
  unfold callState stubRest Reset.trapsAt Sbi.machineCells
  icases Hout with ⟨Hr, Hstack, Hport, Hspare, Hpool, Hwords, Hmc, Hrest⟩
  ihave HF := Reset.handler $$ Hwords
  iframe Hr Hstack Hport Hspare Hpool HF Hmc Hrest

def bootToTree (img : Image) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧ i.treePrefix (GF := GF) k a real state.m ∧
    (BitVec.extractLsb' 0 32 (bootHid (i.hart k))).toNat = i.resources.ids.get k ∧
    (Rust.Fdt.word (Dtb.byte dt) 1).toNat = dt.size ∧ pa.toNat + dt.size ≤ 2^39

theorem treeWitness [Reset.StubWindow] (h : i.Stub k a) (img : Image)
    (hc : Parser img) (fits : img.fits i.config = true) :
    i.bootToTree (GF := GF) k a img := by
  intro firmware g
  have hb := bootShape_bootWitness (i.initial img (a.overlay firmware)) g
  have hs := Reset.witnessAt (i.hart k)
  exact ⟨hb, i.fromResetToTree k a h img hc fits firmware _ hb.2.2.1 hs,
    i.storedId k, i.header.2, h.mapped⟩

end Runtime.Input
end M0
