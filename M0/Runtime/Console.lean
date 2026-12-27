import M0.Runtime.Reset
import M0.Memory.Init.InitMemRust

/-! Continue the same boot execution into Rust, up to the first ECALL.
The console lock is taken from the initialized ELF data. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

variable [platform : Board]

structure Console (img : Image) : Prop extends Assembly img where
  rust : codeOK img Rust.entryRows = true
  rustLayout : img.rustLayoutOK = true

namespace Input

def afterConsole (r : FreeRAM) := (r.takeRows Rust.entryRows).takeSlots Rust.entrySlots

variable {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) (a : Reset.Args)

def consoleArgs (f : RegFile) : Prop :=
  let r := firstRegs f
  Rust.PreservedAt r (bootHid (i.hart k)) pa ∧ r.get 17 = 0x4442434e ∧
    r.get 16 = 2 ∧ r.get 10 = 0x45

theorem argsAtCall {f : RegFile} (h : i.Handoff k f) : i.consoleArgs k f := by
  obtain ⟨_, _, _, _, ha, hb, _⟩ := h
  exact Rust.debug_argsAt (Bss.rustRegs (handoffRegs f)) hb ha

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def callState (f : RegFile) (rest : IProp GF) : IProp GF := iprop%
  gprFile (i.hart k) (firstRegs f) ∗ Rust.stack (f .x1) pa ∗ Rust.port 0x102 ∗
  spareMemory ∗ rest

/-- Discharge a Rust entry continuation by executing the prologue, the
lock acquisition and the instructions that prepare the first ECALL. -/
theorem rustToCall [BootWindow] {f : RegFile} (h : i.Handoff k f)
    (img : Image) (hc : Console img) {real : BootImage} (loaded : img.Loaded real)
    (free : FreeRAM) (rest : IProp GF)
    (hrows : free.rowsOK Rust.entryRows = true := by decide +kernel)
    (hslots : (free.takeRows Rust.entryRows).slotsOK Rust.entrySlots = true := by decide +kernel) :
    resumeAt (i.hart k) (bootConfS f) Rust.firstCall
      (i.callState k f iprop(real.pool (afterConsole free).free ∗ rest)) ⊢
    resumeAt (i.hart k) (bootConfS f) Bss.rustPC
      (i.rustState k f iprop(real.pool free.free ∗ rest)) := by
  let r := Bss.rustRegs (handoffRegs f)
  have hm := img.reserve_rustAt (GF := GF) loaded hc.rustLayout free hrows hslots
  have hp := Rust.entryPath (i.hart k) (bootConfS f) (HandoffAt.enabled (GF := GF) h) r rfl
    (img.pte [] (KA.stackTop - 0x8)) (img.pte [] (KA.stackTop - 0x80)) img hc.rust
  rw [show r.get 1 = f .x1 by rfl, show r.get 11 = pa from (i.rustArgs k _ h).2] at hp
  unfold resumeAt Rust.entry at hp
  unfold resumeAt rustState
  iintro HΦ Hc Hclk Hp HT ⟨Hr, Hspare, Hpool, Hrest⟩
  iapply wpLoop_bupd
  imod hm $$ Hpool with ⟨Hcode, Hstack, Hport, Hpool⟩
  imodintro
  unfold Bss.rustPC
  iapply hp
  iframe Hcode Hc Hclk Hp HT Hr Hstack Hport
  iintro Hc Hclk Hp HT ⟨Hr, Hstack, Hport⟩
  iapply HΦ $$ Hc Hclk Hp HT
  unfold callState firstRegs afterConsole
  iframe Hr Hstack Hport Hspare Hpool Hrest

/-- Enter with an arbitrary conforming supervisor register file. There
are no immediate-width or reset-vector conditions on this entry point. -/
theorem fromHandoffToCall [BootWindow] (f : RegFile) (h : i.Handoff k f)
    (img : Image) (hc : Console img) (fits : img.fits i.config = true)
    (firmware : BootImage) (σ : MState) (hb : bootFacts (i.initial img firmware) σ) :
    memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) (i.hart k)) f ∗ ctxTok (i.hart k) curCtx ∗
    resumeAt (i.hart k) (bootConfS f) Rust.firstCall
      (i.callState k f iprop((i.initial img firmware).pool (afterConsole afterBss).free ∗ i.saved k f))
    ⊢ wpLoop (GF := GF) (i.hart k) := by
  have hboot := i.assembly (GF := GF) k f h img hc.toAssembly fits firmware σ hb
  have hcall := i.rustToCall (GF := GF) k h img hc (i.loaded img firmware fits)
    afterBss (i.saved k f)
  rw [show afterBss.free = bssSpare from rfl] at hcall
  unfold assemblyPrefix handoffRest at hboot
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply hboot
  iframe Hm Hr HT
  iapply hcall $$ HΦ

def consoleState (real : BootImage) (f : RegFile) : IProp GF :=
  i.callState k (Reset.landAt a.hid a.blob f)
    iprop(real.pool (afterConsole afterStub).free ∗ i.stubRest k a f)

def consolePrefix (real : BootImage) (σ : MState) : Prop :=
  let cpu := i.hart k
  let f := σ.regs cpu
  let land := Reset.landAt a.hid a.blob f
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ∗
    resumeAt cpu (bootConfS land) Rust.firstCall (i.consoleState k a real f)
    ⊢ wpLoop (GF := GF) cpu

theorem fromResetToCall [Reset.StubWindow] (h : i.Stub k a)
    (img : Image) (hc : Console img) (fits : img.fits i.config = true)
    (firmware : BootImage) (σ : MState)
    (hb : bootFacts (i.initial img (a.overlay firmware)) σ)
    (hs : Reset.Seed (σ.regs (i.hart k))) :
    i.consolePrefix (GF := GF) k a (i.initial img (a.overlay firmware)) σ := by
  have hbss := i.fromReset (GF := GF) k a h img hc.toAssembly fits firmware σ hb hs
  have hcall := i.rustToCall (GF := GF) k (i.handoff k a h hs) img hc
    (i.loaded img (a.overlay firmware) fits) afterStub (i.stubRest k a (σ.regs (i.hart k)))
  unfold resetPrefix resetRest at hbss
  unfold consolePrefix consoleState
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply hbss
  iframe Hm Hr HT
  iapply hcall $$ HΦ

/-- The hart executes through the console lock acquisition, with the
original boot arguments saved in a2 and a3 at the ECALL boundary. -/
def bootToCall (img : Image) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    let f := Reset.landAt a.hid a.blob (state.m.regs (i.hart k))
    bootShape real g state ∧ i.consolePrefix (GF := GF) k a real state.m ∧ i.consoleArgs k f

theorem consoleWitness [Reset.StubWindow] (h : i.Stub k a) (img : Image)
    (hc : Console img) (fits : img.fits i.config = true) :
    i.bootToCall (GF := GF) k a img := by
  intro firmware g
  have hb := bootShape_bootWitness (i.initial img (a.overlay firmware)) g
  have hs := Reset.witnessAt (i.hart k)
  exact ⟨hb, i.fromResetToCall k a h img hc fits firmware _ hb.2.2.1 hs,
    i.argsAtCall k (i.handoff k a h hs)⟩

end Input
end M0.Runtime
