import M0.Boot.Firmware.SbiHandoff
import M0.DeviceTree.Parser.RustFdt
import M0.Memory.Init.InitMemFdt

/-! From the SBI handoff at the ELF entry through the first successful
return of Fdt::from_ptr. Only the two compiled header checks are assumed
of the input DTB. No intermediate registers, TLB hits or RAM values are
taken from an execution trace. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Image.FdtCode (img : Image) : Prop extends Image.ConsoleCode img where
  calls : codeOK img Sbi.rows = true
  afterPrint : codeOK img Rust.afterRows = true
  constructorOK : codeOK img Fdt.rows = true

def fdtPCs : List PAddr :=
  toConsolePCs ++ Sbi.rows.map Prod.fst ++ Rust.afterRows.map Prod.fst ++ Fdt.rows.map Prod.fst

theorem fdt_count : fdtPCs.length = 320 ∧ fdtPCs.Nodup := by decide +kernel

def afterService (f : RegFile) := Sbi.post (bootConfS f) Sbi.lastCall

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem fdt_config {f : RegFile} (h : HandoffReady f) (hx : Sbi.Extra f) :
    Config (GF := GF) (afterService f) :=
  Sbi.post_config h.enabled (Sbi.ready h hx) _

variable [CurCtx]

def Image.fdtMemory (img : Image) (data : Fdt.Header) : IProp GF := iprop%
  img.consoleMemory img.boot.byte (img.pte [] (KA.stackTop - 0x8)) (img.pte [] (KA.stackTop - 0x80)) ∗
  windows img Sbi.rows ∗ windows img Rust.afterRows ∗ hartSlot (img.word hartPA.toNat) ∗
  windows img Fdt.rows ∗ Fdt.spills (img.pte [] (KA.stackTop - 0x88)) (img.pte [] (KA.stackTop - 0x90)) ∗
  Fdt.result (img.pte [] (KA.stackTop - 0x40)) (img.pte [] (KA.stackTop - 0x38)) (Fdt.initialWords img) ∗
  Fdt.headerBytes data

def fdtState (cpu : CPU) (f : RegFile) (data : Fdt.Header) : IProp GF := iprop%
  ∃ r, ⌜Sbi.Live r⌝ ∗ gprFile cpu (Fdt.returnRegs (fdtRegs r) data) ∗
    Fdt.headerBytes data ∗ Fdt.spills ((fdtRegs r).get 8) ((fdtRegs r).get 9) ∗
    Fdt.result dtbVA (BitVec.setWidth 64 (Fdt.word data 1)) (Fdt.word data) ∗
    hartSlot 0 ∗ Rust.stack (f .x1) dtb ∗ Rust.port 2 ∗ spareMemory ∗ Sbi.trap cpu (f .mtvec)

def Image.fdtBlock (img : Image) (cpu : CPU) (f : RegFile) (data : Fdt.Header) (F : IProp GF) :
    Prop :=
  img.fdtMemory data ∗ startCells cpu f ∗ Sbi.machineCells cpu f ∗ F ∗
    resumeAt cpu (afterService f) fdtReturn iprop(fdtState cpu f data ∗ F)
      ⊢ wpLoop cpu

/-- Allows a supervisor entered via MRET, which has MPIE set, as well as
the original direct handoff. Both yield the same ECALL trap state. -/
theorem fdt_block_ready (img : Image) (hc : img.FdtCode) (cpu : CPU) (f : RegFile)
    (h : HandoffReady f) (hr : Sbi.Ready (bootConfS f)) (ht : f .tcontrol = 0#64)
    (data : Fdt.Header) (ha : Fdt.Accepts data)
    (F : IProp GF) (hs : Sbi.Service cpu (f .mtvec) F)
    (hd : BitVec.extractLsb' 0 2 (f .mtvec) = 0#2) :
    img.fdtBlock cpu f data F := by
  have h1 := first_call_block (GF := GF) img hc.toConsoleCode cpu f h img.boot.byte
    (img.pte [] (KA.stackTop - 0x8)) (img.pte [] (KA.stackTop - 0x80))
  have h2 := Sbi.calls hs hd img (bootConfS f) (firstRegs f) h.enabled
    hr (Sbi.firstArgs h) hc.calls
  have hk : Config (GF := GF) (afterService f) := Sbi.post_config h.enabled hr _
  rw [show Sbi.lastCall + 4 = afterPrint by decide +kernel] at h2
  unfold Image.firstCallBlock resumeAt at h1
  unfold Sbi.resume at h2
  unfold Image.fdtBlock Image.fdtMemory resumeAt
  iintro ⟨⟨Hm, Hs, Ha, Hid, Hfdt, Hspills, Hres, Hheader⟩, Hstart, Hmc, HF, HΦ⟩
  iapply h1
  iframe Hm Hstart
  iintro Hc Hclk Hp HT Hout
  unfold atConsole
  icases Hout with ⟨Hr, Hstack, Hport, Hspare⟩
  ihave Htrap := Sbi.trap_ready_of_tcontrol cpu ht $$ Hmc
  iapply h2
  iframe Hs Hc Hclk Hp HT Hr Htrap HF
  iintro %r %hl %_ Hc Hclk Hp HT Hr Htrap HF
  have h3 := Rust.afterPath cpu (afterService f) hk r hl.1 (img.word hartPA.toNat)
    (Rust.stack (f .x1) dtb) img hc.afterPrint
  have h4 := Fdt.constructorPath (blob := dtb) ⟨by decide, by decide⟩ cpu (afterService f) hk (fdtRegs r) hl.1.sp rfl rfl rfl data ha
    (img.pte [] (KA.stackTop - 0x88)) (img.pte [] (KA.stackTop - 0x90)) (img.pte [] (KA.stackTop - 0x40))
    (img.pte [] (KA.stackTop - 0x38)) (Fdt.initialWords img) img hc.constructorOK
  rw [show BitVec.extractLsb' 0 32 (0 : BitVec 64) = 0 by decide] at h3
  rw [show fdtRegsAt dtb r = fdtRegs r by rfl] at h3
  rw [show linearVA dtb = dtbVA by rfl] at h4
  unfold resumeAt at h3 h4
  unfold afterService at h3 h4 ⊢
  iapply h3
  iframe Ha Hc Hclk Hp HT Hr Hid Hstack Hport
  iintro Hc Hclk Hp HT ⟨Hr, Hid, Hstack, Hport⟩
  iapply h4
  iframe Hfdt Hc Hclk Hp HT Hr Hheader Hspills Hres
  iintro Hc Hclk Hp HT ⟨Hr, Hheader, Hspills, Hres⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iframe HF
  unfold fdtState
  iexists r
  iframe Hr Hheader Hspills Hres Hid Hstack Hport Hspare Htrap
  ipureintro
  exact hl

theorem fdt_block (img : Image) (hc : img.FdtCode) (cpu : CPU) (f : RegFile)
    (h : HandoffReady f) (hx : Sbi.Extra f) (data : Fdt.Header) (ha : Fdt.Accepts data)
    (F : IProp GF) (hs : Sbi.Service cpu (f .mtvec) F)
    (hd : BitVec.extractLsb' 0 2 (f .mtvec) = 0#2) :
    img.fdtBlock cpu f data F :=
  fdt_block_ready img hc cpu f h (Sbi.ready h hx) hx.2.2 data ha F hs hd

end M0
