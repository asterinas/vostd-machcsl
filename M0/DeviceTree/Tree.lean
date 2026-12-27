import M0.DeviceTree.Header
import M0.DeviceTree.ParserMemory

/-! Continue the same machine through the 17 console ECALLs and the
successful return of Fdt::from_ptr. The DTB is obtained from the boot
image. The postcondition retains the ten decoded big-endian words. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

private theorem sameRegs (pa : PAddr) {r rs : RegMap} (hret : Sbi.Returns r rs)
    (h16 : r.get 16 = 2) : Rust.fdtRegsAt pa rs = Rust.fdtRegsAt pa r := by
  have set16 : r.set 16 2 = r := by
    funext j
    unfold RegMap.set
    split
    · subst j
      exact h16.symm
    rfl
  funext j
  by_cases h₁ : j = 10
  · simp [Rust.fdtRegsAt, RegMap.set, h₁]
  by_cases h₂ : j = 11
  · simp [Rust.fdtRegsAt, RegMap.set, h₂]
  have fix := hret j h₁ h₂
  rw [set16] at fix
  simp only [Rust.fdtRegsAt, RegMap.set, fix]

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def treeState (f : RegFile) (rest : IProp GF) : IProp GF := iprop%
  ∃ r, ⌜Sbi.LiveAt (bootHid (i.hart k)) pa r ∧ r = firstRegs f⌝ ∗
    gprFile (i.hart k) (Rust.Fdt.returnRegs (Rust.fdtRegsAt pa r) (Dtb.byte dt)) ∗
    Rust.Fdt.headerAt pa (Dtb.byte dt) ∗
    Rust.Fdt.spills ((Rust.fdtRegsAt pa r).get 8) ((Rust.fdtRegsAt pa r).get 9) ∗
    Rust.Fdt.result (Rust.linearVA pa) (BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1))
      (Rust.Fdt.word (Dtb.byte dt)) ∗
    Rust.hartSlot (BitVec.extractLsb' 0 32 (bootHid (i.hart k))) ∗
    Rust.stack (f .x1) pa ∗ Rust.port 2 ∗ spareMemory ∗ Sbi.trap (i.hart k) (f .mtvec) ∗ rest

def afterTree (r : FreeRAM) (blob : PAddr) := r.takeSbi.takeParser.takeRange blob 40

/-- The service may change its two return registers on every call.
No constraint on their values is needed by the rest of this path. -/
theorem callToTree [BootWindow] {f : RegFile} (h : i.Handoff k f)
    (hr : Sbi.Ready (bootConfS f)) (ht : f .tcontrol = 0#64)
    (place : Rust.Fdt.Reachable pa) (img : Image) (hc : Parser img)
    (fits : img.fits i.config = true) (firmware : BootImage)
    (F : IProp GF) (hs : Sbi.Service (i.hart k) (f .mtvec) F)
    (hd : BitVec.extractLsb' 0 2 (f .mtvec) = 0#2)
    (r : FreeRAM) (mem : ParserMemory r) (rest : IProp GF) :
    let real := i.initial img firmware
    resumeAt (i.hart k) (afterService f) Rust.fdtReturn
      (i.treeState k f iprop(real.pool (afterTree r pa).free ∗ F ∗ rest)) ⊢
    resumeAt (i.hart k) (bootConfS f) Rust.firstCall
      (i.callState k f iprop(real.pool r.free ∗ F ∗ Sbi.machineCells (i.hart k) f ∗ rest)) := by
  have loaded := i.loaded img firmware fits
  have sm := img.reserve_sbiAt (GF := GF) loaded hc.sbiLayout r mem.sbi mem.post mem.hart
  have fm := img.reserve_fdtAt (GF := GF) loaded hc.fdtLayout r.takeSbi pa place.ram
    (i.headerFree mem hc fits) mem.parser mem.slots
  have enabled := HandoffAt.enabled (GF := GF) h
  have args : Sbi.ArgsAt (bootHid (i.hart k)) pa (firstRegs f) := by
    obtain ⟨hl, h17, h16, h10⟩ := i.argsAtCall k h
    exact ⟨⟨hl, h17, show (firstRegs f).get 3 = KA.cpuLocal from rfl⟩, h16, by rw [h10]; decide⟩
  have h2 := Sbi.callsAt hs hd img (bootConfS f) (firstRegs f) enabled hr args hc.calls
  have hk : Config (GF := GF) (afterService f) := Sbi.post_config enabled hr _
  rw [show Sbi.lastCall + 4 = Rust.afterPrint by decide +kernel] at h2
  unfold Sbi.resume at h2
  dsimp only
  unfold resumeAt callState
  iintro HΦ Hc Hclk Hp HT ⟨Hr, Hstack, Hport, Hspare, Hpool, HF, Hmc, Hrest⟩
  iapply wpLoop_bupd
  imod sm $$ Hpool with ⟨Hs, Ha, Hid, Hpool⟩
  imod fm $$ Hpool with ⟨Hfdt, Hspills, Hres, Hbytes, Hpool⟩
  imodintro
  ihave Hheader := i.headerBytes img firmware $$ Hbytes
  ihave Htrap := Sbi.trap_ready_of_tcontrol (i.hart k) ht $$ Hmc
  iapply h2
  iframe Hs Hc Hclk Hp HT Hr Htrap HF
  iintro %rs %hl %hret Hc Hclk Hp HT Hr Htrap HF
  have h3 := Rust.afterPath (i.hart k) (afterService f) hk rs hl.1 (img.word Rust.hartPA.toNat)
    (Rust.stack (f .x1) pa) img hc.afterPrint
  have h4 := Rust.Fdt.constructorPath place (i.hart k) (afterService f) hk (Rust.fdtRegsAt pa rs)
    hl.1.sp rfl rfl rfl (Dtb.byte dt) i.header.1
    (img.pte [] (KA.stackTop - 0x88)) (img.pte [] (KA.stackTop - 0x90))
    (img.pte [] (KA.stackTop - 0x40)) (img.pte [] (KA.stackTop - 0x38))
    (Rust.Fdt.initialWords img) img hc.constructorOK
  unfold resumeAt at h3 h4
  unfold afterService at h3 h4 ⊢
  iapply h3
  iframe Ha Hc Hclk Hp HT Hr Hid Hstack Hport
  iintro Hc Hclk Hp HT ⟨Hr, Hid, Hstack, Hport⟩
  iapply h4
  iframe Hfdt Hc Hclk Hp HT Hr Hheader Hspills Hres
  iintro Hc Hclk Hp HT ⟨Hr, Hheader, Hspills, Hres⟩
  iapply HΦ $$ Hc Hclk Hp HT
  unfold treeState afterTree
  have same := sameRegs pa hret args.2.1
  iexists (firstRegs f)
  rw [← same]
  iframe Hr Hheader Hspills Hres Hid Hstack Hport Hspare Htrap Hpool HF Hrest
  ipureintro
  exact ⟨args.1, rfl⟩

end M0.Runtime.Input
