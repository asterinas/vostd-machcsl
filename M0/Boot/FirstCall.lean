import M0.Boot.Paging.Bss
import M0.Code.Checks
import M0.Boot.RustEntry

/-! The complete supervisor prefix before the first firmware call. The
link from the assembler to Rust uses the actual post-jump register file. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def firstRegs (f : RegFile) : RegMap := Rust.callRegs (Bss.rustRegs (handoffRegs f))

theorem first_args {f : RegFile} (h : HandoffReady f) :
    Rust.Preserved (firstRegs f) ∧ (firstRegs f).get 17 = 0x4442434e ∧
      (firstRegs f).get 16 = 2 ∧ (firstRegs f).get 10 = 0x45 := by
  obtain ⟨_, _, _, _, ha0, ha1, _⟩ := h
  exact Rust.debug_args _ ha1 ha0

/-- Each item is an instruction fetched along this execution. Only the
four loop body addresses repeat, and only the guard runs on exit. -/
def toConsolePCs : List PAddr :=
  barePCs Bare.entryPC Bare.prefixRows ++
  Switch.rows.map Prod.fst ++ [highPC] ++ Bss.rows.map Prod.fst ++ Rust.entryRows.map Prod.fst

theorem toConsole_count : toConsolePCs.length = 108 ∧ toConsolePCs.Nodup := by
  decide +kernel

def bootConfS (f : RegFile) : MConf := Switch.enabled (MConf.ofRegs f)

section
variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem HandoffAt.enabled [TorRam] {f : RegFile} {hid blob : PAddr} (h : HandoffAt f hid blob) :
    Config (GF := GF) (bootConfS f) := by
  have hc := h.bare (GF := GF)
  obtain ⟨_, _, _, _, _, _, _, _, he, hmie, _⟩ := h
  exact ⟨Switch.enabled_ok hc he, hmie, he⟩

variable [CurCtx]

def startCells (cpu : CPU) (f : RegFile) : IProp GF := iprop%
  confCells cpu (DFrac.own 1) .Supervisor (MConf.ofRegs f) ∗ clockCells cpu ∗
  pcIs cpu (f .PC) ∗ ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] (f .tlb) ∗
  gprFile cpu (handoffRegs f)

def spareMemory : IProp GF := iprop%
  Bss.region Bss.startPA (fun _ => 0) Bss.size ∗ Bare.cells Bare.after spareStores ∗
  bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0)

end

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def Image.consoleMemory (img : Image) (bytes : Nat → BitVec 8)
    (ra saved : PAddr) : IProp GF := iprop%
  img.bootMemory ∗ windows img Bss.rows ∗ Bss.region Bss.startPA bytes Bss.size ∗
  bytesPointsTo (KA.rootPageTable + 0x800) 8 (DFrac.own 1) (bootLeaf 0) ∗ windows img Rust.entryRows ∗
  Rust.stack ra saved ∗ Rust.port 2

def atConsole (cpu : CPU) (f : RegFile) : IProp GF := iprop%
  gprFile cpu (firstRegs f) ∗ Rust.stack (f .x1) dtb ∗ Rust.port 0x102 ∗ spareMemory

def Image.firstCallBlock (img : Image) (cpu : CPU) (f : RegFile) (bytes : Nat → BitVec 8)
    (ra saved : PAddr) : Prop :=
  img.consoleMemory bytes ra saved ∗ startCells cpu f ∗
    resumeAt cpu (bootConfS f) Rust.firstCall (atConsole cpu f) ⊢ wpLoop (GF := GF) cpu

structure Image.ConsoleCode (img : Image) : Prop where
  prefixOK : Bare.matchesELF img Bare.entryPC Bare.prefixRows = true
  switchOK : Switch.codeOK img Switch.rows = true
  identity : img.pte [] KA.rootPageTable = bootLeaf 0
  high : img.word highPA.toNat = highRow.word
  bss : codeOK img Bss.rows = true
  rust : codeOK img Rust.entryRows = true

theorem first_call_block (img : Image) (hc : img.ConsoleCode) (cpu : CPU) (f : RegFile)
    (h : HandoffReady f) (bytes : Nat → BitVec 8) (ra saved : PAddr) :
    img.firstCallBlock (GF := GF) cpu f bytes ra saved := by
  have h1 := boot_block (GF := GF) img cpu f h hc.prefixOK hc.switchOK hc.identity hc.high
  have hk := h.enabled (GF := GF)
  have h2 := Bss.toRust cpu hk (handoffRegs f) bytes img hc.bss
  let r := Bss.rustRegs (handoffRegs f)
  have h3 := Rust.entryPath cpu (bootConfS f) hk r rfl ra saved img hc.rust
  have hd : r.get 11 = dtb := h.2.2.2.2.2.1
  rw [hd, show r.get 1 = f .x1 by rfl] at h3
  unfold Image.bootBlock afterBoot at h1
  unfold Image.firstCallBlock Image.consoleMemory startCells
  unfold resumeAt at h2 h3 ⊢
  iintro ⟨⟨Hboot, Hb, Hdata, Hl, Hrust, Hstack, Hport⟩, ⟨Hc, Hclk, Hp, HT, Htlb, Hr⟩, HΦ⟩
  iapply h1
  iframe Hboot Hc Hclk Hp HT Htlb Hr
  iintro Hc Hclk Hp Hh Hr Hsp Hlow
  ihave HT := fromHigh cpu $$ [Hh Hl]
  · iframe Hh Hl
  unfold bootConfS at h2 h3 ⊢
  iapply h2
  iframe Hb Hc Hclk Hp HT Hr Hdata
  iintro Hc Hclk Hp HT ⟨Hr, Hz⟩
  unfold Bss.rustPC
  unfold Rust.entry r at h3
  iapply h3
  iframe Hrust Hc Hclk Hp HT Hr Hstack Hport
  iintro Hc Hclk Hp HT ⟨Hr, Hstack, Hport⟩
  iapply HΦ $$ Hc Hclk Hp HT
  unfold atConsole spareMemory firstRegs
  iframe Hr Hstack Hport Hz Hsp Hlow

end M0
