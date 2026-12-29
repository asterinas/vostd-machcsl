import M0.Runtime.TailMemoryPool

/-! Put the live FDT, the saved Rust frames, the partially initialized
BSS and the new data reservations into one byte-addressable state.
The remaining pool and persistent code windows stay with the caller. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt M0.Early

set_option maxHeartbeats 7000000
set_option maxRecDepth 32768

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem joinStatus :
    status (GF := GF) oncePA 2 ∗ Bss.afterGlobals ⊢
    block oncePA 8 (nthByte (n := 8) 2) ∗
      (Tail.bssGap 0).own ∗ (Tail.bssGap 1).own ∗ (Tail.bssGap 2).own := by
  have low : status (GF := GF) oncePA 2 ⊢ block oncePA 4 (nthByte (n := 8) 2) := by
    apply block_congr (xs := nthByte (n := 4) 2)
    have same : ∀ j : Fin 4, nthByte (n := 4) 2 j = nthByte (n := 8) 2 j := by decide +kernel
    exact fun j hj => same ⟨j,hj⟩
  have high : block (GF := GF) (oncePA + 4) 4 (fun _ => 0) ⊢
      block (oncePA + 4) 4 (fun j => nthByte (n := 8) 2 (4+j)) := by
    apply block_congr
    have zero : ∀ j : Fin 4, 0 = nthByte (n := 8) 2 (4+j.val) := by decide +kernel
    exact fun j hj => zero ⟨j,hj⟩
  have both := (sep_mono low high).trans (block_split oncePA 4 4 (nthByte (n := 8) 2)).2
  have parts : Bss.afterGlobals (GF := GF) =
      iprop(block (oncePA + 4) 4 (fun _ => 0) ∗
        (Tail.bssGap 0).own ∗ (Tail.bssGap 1).own ∗ (Tail.bssGap 2).own ∗ emp) := rfl
  rw [parts]
  iintro ⟨Ho,Hz,Hfirst,Hmid,Hlast,_⟩
  iframe Hfirst Hmid Hlast
  iapply both
  iframe Ho Hz

private theorem findParts (cpu : CPU) (img : Image) (pa : PAddr) (dt : File) (r : RegMap) :
    State.own (GF := GF) cpu (Find.result img pa dt r) ⊢
      gprFile cpu (Find.regs pa dt r) ∗ block initStackPA initStackSize (Find.stack img pa dt r) ∗
      status oncePA 2 ∗ block globalPA 56 (Tail.fromWords (record pa dt)) ∗
      block initRoPA initRoSize (roBytes img) ∗ block pa dt.size (Dtb.byte dt) := by
  change gprFile cpu (Find.regs pa dt r) ∗ block initStackPA initStackSize (Find.stack img pa dt r) ∗
      status oncePA 2 ∗ block globalPA 56 (Tail.fromWords (record pa dt)) ∗
      block initRoPA initRoSize (roBytes img) ∗ block pa dt.size (Dtb.byte dt) ∗ emp ⊢@{IProp GF} _
  iintro ⟨Hr, Hs, Hstatus, Hg, Hro, Hd, _⟩
  iframe Hr Hs Hstatus Hg Hro Hd

variable {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw) (k : Fin i.config.harts)

private def slots (img : Image) (f : RegFile) (old : RegMap) : IProp GF :=
  let q := Rust.Fdt.returnRegs (Rust.fdtRegsAt pa old) (Dtb.byte dt)
  iprop(Rust.port 2 ∗ bytesPointsTo (KA.highPA KA.loadedOffset) 8 (DFrac.own 1) 0xffffffff00000000 ∗
      block savePA 72 (Tail.fromWords (Rust.PostFdt.saved q)) ∗
      block (savePA + 72) 16 (Tail.fromWords (outer q)) ∗
      bytesPointsTo (KA.stackTop - 0x80) 8 (DFrac.own 1) pa ∗
      block copyPA 56 (Tail.fromWords (record pa dt)) ∗
      block Rust.Fdt.resultPA 56 (Tail.fromWords (record pa dt)) ∗
      bytesPointsTo (KA.stackTop - 8) 8 (DFrac.own 1) (f .x1) ∗
      block Tail.idPA 8 (Tail.fromImage img Tail.idPA) ∗
      block Tail.countPA 4 (Tail.fromImage img Tail.countPA) ∗
      block Tail.loggerPA 16 (Tail.fromImage img Tail.loggerPA) ∗
      Rust.hartSlot (BitVec.extractLsb' 0 32 (bootHid (i.hart k))) ∗ emp)

private def residual (f : RegFile) (rest : IProp GF) : IProp GF := iprop%
  Bare.cells Bare.after [(KA.fallbackL3 + 0xff0, kPtr KA.l2PPN)] ∗
  bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) ∗ Sbi.trap (i.hart k) (f .mtvec) ∗ rest

private theorem savedSlots (img : Image) (f : RegFile) (old : RegMap) (rest : IProp GF) :
    i.onceFrame k f old rest ∗
      block Tail.idPA 8 (Tail.fromImage img Tail.idPA) ∗
      block Tail.countPA 4 (Tail.fromImage img Tail.countPA) ∗
      block Tail.loggerPA 16 (Tail.fromImage img Tail.loggerPA) ⊢
      Bss.afterGlobals ∗ i.slots k img f old ∗ i.residual k f rest := by
  unfold onceFrame
  dsimp only
  iintro ⟨⟨Hresult, Hcopy, Hsave, Houter, Hbss, Hhart, Hstack, Hport, Hbare, Hroot, Htrap, Hrest⟩,
    Hid, Hcpu, Hlog⟩
  iframe Hbss
  unfold Rust.stack
  icases Hstack with ⟨Hra, Hdtb⟩
  simp only [spareStores, Bare.cells, Bare.after]
  icases Hbare with ⟨Hoff, Hfallback⟩
  let q := Rust.Fdt.returnRegs (Rust.fdtRegsAt pa old) (Dtb.byte dt)
  have w7 (a : PAddr) : words (GF := GF) a 7 (record pa dt) ⊢
      block a 56 (Tail.fromWords (record pa dt)) := words_block a 7 _
  have w9 : words (GF := GF) savePA 9 (Rust.PostFdt.saved q) ⊢
      block savePA 72 (Tail.fromWords (Rust.PostFdt.saved q)) := words_block savePA 9 _
  have w2 : words (GF := GF) (savePA + 72) 2 (outer q) ⊢
      block (savePA + 72) 16 (Tail.fromWords (outer q)) := words_block _ 2 _
  rw [show Rust.Fdt.resultPacked (GF := GF) (Rust.linearVA pa)
      (BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1)) (Rust.Fdt.word (Dtb.byte dt)) =
      words Rust.Fdt.resultPA 7 (record pa dt) by rfl]
  ihave Hresult := w7 Rust.Fdt.resultPA $$ Hresult
  ihave Hcopy := w7 copyPA $$ Hcopy
  ihave Hsave := w9 $$ Hsave
  ihave Houter := w2 $$ Houter
  isplitr [Hfallback Hroot Htrap Hrest]
  · unfold slots
    dsimp only
    iframe Hport Hoff Hid Hcpu Hlog Hhart Hsave Houter Hdtb Hcopy Hresult Hra
  simp only [residual, Bare.cells, Bare.after]
  iframe Hfallback Hroot Htrap Hrest

private theorem shape (img : Image) (f : RegFile) (r old : RegMap) :
    State.own (GF := GF) (i.hart k) ⟨Find.regs pa dt r, i.tailMem k img f r old⟩ =
    iprop(gprFile (i.hart k) (Find.regs pa dt r) ∗
      block initStackPA initStackSize (Find.stack img pa dt r) ∗ block pa dt.size (Dtb.byte dt) ∗
      block initRoPA initRoSize (roBytes img) ∗ block globalPA 56 (Tail.fromWords (record pa dt)) ∗
      block Tail.deepPA Tail.deepSize (Tail.fromImage img Tail.deepPA) ∗
      block oncePA 8 (nthByte (n := 8) 2) ∗ (Tail.bssGap 1).own ∗
      status earlyPA 1 ∗ (Tail.bssGap 2).own ∗ (Tail.bssGap 0).own ∗
      block Tail.dataPA Tail.dataSize (Tail.fromImage img Tail.dataPA) ∗
      block Tail.apPA (Tail.apSize i.config) (Tail.fromImage img Tail.apPA) ∗
      i.slots k img f old) := by rfl

theorem tailMemory (img : Image) (hc : Parser img) (fits : img.fits i.config = true)
    (ok : i.tailOK img = true) (f : RegFile) (firmware : BootImage) (rest : IProp GF) :
    let real := i.initial img firmware
    i.findState k img f real rest ⊢
      ∃ r old, ⌜Chosen.Args pa r ∧ Find.Args img pa dt r ∧ Sbi.LiveAt (bootHid (i.hart k)) pa old ∧
        r = atChosen pa dt f ∧ old = firstRegs f⌝ ∗
      State.own (i.hart k) ⟨Find.regs pa dt r, i.tailMem k img f r old⟩ ∗
      real.pool i.tailPool.free ∗ i.tailFrame k img f rest := by
  have pool := i.takeTail (GF := GF) img hc fits ok firmware
  dsimp only at pool ⊢
  unfold afterFind at pool
  unfold findState
  iintro ⟨%r, %hr, Hstate, He, Hpool, Hprev, Hcall, Hcode, %old, %hold, Hframe⟩
  icases pool $$ Hpool with ⟨Hdeep, Hdata, Hid, Hcpu, Hlog, Hap, Hpool⟩
  icases findParts _ img pa dt r $$ Hstate with ⟨Hr, Hs, Hstatus, Hg, Hro, Hd⟩
  icases i.savedSlots k img f old rest $$ [Hframe Hid Hcpu Hlog] with ⟨Hbss, Hslots, Hrest⟩
  · iframe Hframe Hid Hcpu Hlog
  icases joinStatus $$ [Hstatus Hbss] with ⟨Honce, Hfirst, Hmore, Hafter⟩
  · iframe Hstatus Hbss
  iexists r, old
  isplit
  · ipureintro
    exact ⟨hr.1, hr.2.1, hold.1, hr.2.2, hold.2⟩
  iframe Hpool
  isplitr [Hprev Hcall Hcode Hrest]
  · rw [shape]
    iframe Hr Hs Hd Hro Hg Hdeep Honce Hmore He Hafter Hfirst Hdata Hap Hslots
  unfold tailFrame residual
  iframe Hprev Hcall Hcode Hrest

end M0.Runtime.Input
