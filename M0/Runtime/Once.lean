import M0.Runtime.OnceMemory
import M0.Boot.PostFdt.PostFdt
import M0.Memory.Init.InitMemZero

/-! From the FDT constructor to entry into the EarlyBootInfo builder.
The first Once publishes the parsed FDT. The second Once is acquired
and still in progress. Both LR/SC loops allow arbitrarily many retries. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def record (pa : PAddr) (dt : File) : WordArray :=
  Rust.Fdt.packAt (Rust.linearVA pa) (BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1))
    (Rust.Fdt.word (Dtb.byte dt))

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

omit platform in
theorem recordWords (base : PAddr) (file : File) (j : Fin 5) :
    (record base file (j.val + 2)).toNat =
      Fdt.word file (4 * (2*j.val + 1)) * 2^32 + Fdt.word file (4 * (2*j.val)) := by
  simp only [record, Rust.Fdt.packAt, show j.val + 2 ≠ 0 by omega, show j.val + 2 ≠ 1 by omega,
    ite_false, BitVec.toNat_append_eq_mul_add, headerWord,
    show 2 * (j.val + 2) - 3 = 2*j.val + 1 by omega, show 2 * (j.val + 2) - 4 = 2*j.val by omega]

include i in
theorem recordStart : record pa dt 0 = Rust.linearVA pa ∧ (record pa dt 1).toNat = dt.size := by
  refine ⟨rfl, ?_⟩
  change (BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1)).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), i.header.2]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Resources preserved across both initializers, including the complete
DTB file and the stack slots saved by the second call. -/
def onceFrame (f : RegFile) (r : RegMap) (rest : IProp GF) : IProp GF :=
  let q := Rust.Fdt.returnRegs (Rust.fdtRegsAt pa r) (Dtb.byte dt)
  iprop(Rust.Fdt.resultPacked (Rust.linearVA pa) (BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1))
      (Rust.Fdt.word (Dtb.byte dt)) ∗
    words copyPA 7 (record pa dt) ∗ words savePA 9 (Rust.PostFdt.saved q) ∗ words (savePA + 72) 2 (outer q) ∗
    Bss.afterGlobals ∗ Rust.hartSlot (BitVec.extractLsb' 0 32 (bootHid (i.hart k))) ∗
    Rust.stack (f .x1) pa ∗ Rust.port 2 ∗ Bare.cells Bare.after spareStores ∗
    bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) ∗
    Sbi.trap (i.hart k) (f .mtvec) ∗ rest)

def atOnce (base : PAddr) (file : File) (f : RegFile) : RegMap :=
  exitRegs base (Rust.Fdt.returnRegs (Rust.fdtRegsAt base (firstRegs f)) (Dtb.byte file))
    (record base file)

def onceState (img : Image) (f : RegFile) (real : BootImage) (rest : IProp GF) : IProp GF := iprop%
  ∃ r, ⌜(Early.readyAt pa r ∧ bootGP r) ∧ r = atOnce pa dt f⌝ ∗ gprFile (i.hart k) r ∗
    words globalPA 7 (record pa dt) ∗ status oncePA 2 ∗ status earlyPA 1 ∗
    fileBytes pa dt ∗ real.pool (onceRAM pa dt).takePostFdt.free ∗ windows img rows ∗
    ∃ old, ⌜Sbi.LiveAt (bootHid (i.hart k)) pa old ∧ old = firstRegs f⌝ ∗ i.onceFrame k f old rest

theorem treeToOnce [BootWindow] (f : RegFile) (hk : Config (GF := GF) (afterService f))
    (mapped : pa.toNat + 40 ≤ 2^39) (img : Image) (hc : OnceCode img)
    (fits : img.fits i.config = true) (firmware : BootImage) (rest : IProp GF) :
    let real := i.initial img firmware
    resumeAt (i.hart k) (afterService f) (rv_pc% KA.infoSlow [49]) (i.onceState k img f real rest) ⊢
    resumeAt (i.hart k) (afterService f) Rust.fdtReturn
      (i.treeState k f iprop(real.pool (afterTree parserRAM pa).free ∗ rest)) := by
  have free := i.onceFree hc.toParser fits
  have alloc := img.reserve_postFdt_from (GF := GF) (i.loaded img firmware fits) hc.onceLayout
    (onceRAM pa dt) free.1 free.2
  unfold onceRAM parserRAM at alloc
  have body := i.recoverDtb (GF := GF) kernelMemory hc.toParser fits firmware
  dsimp only at body ⊢
  unfold resumeAt treeState spareMemory
  iintro HΦ Hc Hclk Hp HT Hout
  icases Hout with ⟨%r, %hlive, Hr, Hhead, Hspill, Hres, Hhart, Hstack, Hport,
    ⟨Hbss, Hbare, Hleaf⟩, Htrap, Hpool, Hrest⟩
  icases body $$ [Hhead Hpool] with ⟨Hfile, Hpool⟩
  · iframe Hhead Hpool
  iapply wpLoop_bupd
  imod alloc $$ Hpool with ⟨#Hcode, Hcopy, Hsave, Hpool⟩
  imodintro
  icases Bss.split_globals $$ Hbss with ⟨Hglobal, Honce, Hearly, Hbss⟩
  let v := Rust.fdtRegsAt pa r
  let q := Rust.Fdt.returnRegs v (Dtb.byte dt)
  let len := BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1)
  let cs := fun j => img.pte [] (copyPA + BitVec.ofNat 64 (8 * j))
  let ss := fun j => img.pte [] (savePA + BitVec.ofNat 64 (8 * j))
  have hp := postPath pa mapped (i.hart k) _ hk q (Rust.Fdt.return_sp _ _) len
    (Rust.Fdt.word (Dtb.byte dt)) cs ss (fun _ => 0) (v.get 8) (v.get 9) (f .x1) img hc.once
  unfold resumeAt at hp
  iapply hp
  iframe Hcode Hc Hclk Hp HT Hr Hres Hcopy Hsave Hglobal Honce Hearly Hspill Hstack
  iintro Hc Hclk Hp HT ⟨Hr, Hres, Hcopy, Hsave, Hglobal, Honce, Hearly, Houter, Hstack⟩
  iapply HΦ $$ Hc Hclk Hp HT
  unfold onceState record onceRAM parserRAM
  iexists (exitRegs pa q (Rust.Fdt.packAt (Rust.linearVA pa) len (Rust.Fdt.word (Dtb.byte dt))))
  isplit
  · ipureintro
    refine ⟨⟨exitReady pa _ _, hlive.1.2.2⟩, ?_⟩
    unfold q v
    rw [hlive.2]
    rfl
  iframe Hr Hglobal Honce Hearly Hfile Hpool Hcode
  iexists r
  isplit
  · ipureintro
    exact hlive
  unfold onceFrame record
  dsimp only
  iframe Hres Hcopy Hsave Houter Hbss Hhart Hstack Hport Hbare Hleaf Htrap Hrest

end M0.Runtime.Input
