import M0.DeviceTree.ChosenMemory

/-! Pass the published header and all the actual DTB bytes to the
chosen-node search. No header field is taken from a reference fixture. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt
open M0.Early

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def searchMemory (img : Image) (base : PAddr) (file : File) : Memory :=
  [⟨initStackPA, initStackSize, stackBytes img⟩,
   ⟨oncePA, 4, nthByte (n := 4) 2⟩,
   ⟨globalPA, 56, fun j => nthByte (n := 8) (record base file (j / 8)) (j % 8)⟩,
   ⟨initRoPA, initRoSize, roBytes img⟩,
   ⟨base, file.size, Dtb.byte file⟩]

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem readyToSearch (cpu : CPU) (r : RegMap) (img : Image) (base : PAddr) (file : File) :
    gprFile cpu r ∗ words globalPA 7 (record base file) ∗ status oncePA 2 ∗
    block initStackPA initStackSize (stackBytes img) ∗ block initRoPA initRoSize (roBytes img) ∗
    fileBytes base file ⊢ State.own (GF := GF) cpu ⟨r, searchMemory img base file⟩ := by
  have hg : words (GF := GF) globalPA 7 (record base file) ⊢ block globalPA 56
      (fun j => nthByte (n := 8) (record base file (j / 8)) (j % 8)) :=
    words_block globalPA 7 (record base file)
  simp only [State.own, owns, Span.own, searchMemory]
  rw [show block (GF := GF) oncePA 4 (nthByte (n := 4) 2) = status oncePA 2 by rfl,
    show block (GF := GF) base file.size (Dtb.byte file) = fileBytes base file by rfl]
  iintro ⟨Hr, Hg, Ho, Hs, Hro, Hd⟩
  ihave Hw := hg $$ Hg
  iframe Hr Hs Ho Hw Hro Hd

def atChosen (base : PAddr) (file : File) (f : RegFile) : RegMap :=
  Chosen.regs base (atOnce base file f)

def chosenState (img : Image) (f : RegFile) (real : BootImage) (rest : IProp GF) : IProp GF := iprop%
  ∃ r, ⌜Chosen.Args pa r ∧ r = atChosen pa dt f⌝ ∗ State.own (i.hart k) ⟨r, searchMemory img pa dt⟩ ∗
    status earlyPA 1 ∗ real.pool (afterCall (onceRAM pa dt).takePostFdt).free ∗
    windows img rows ∗ windows img Chosen.code ∗
    ∃ old, ⌜Sbi.LiveAt (bootHid (i.hart k)) pa old ∧ old = firstRegs f⌝ ∗ i.onceFrame k f old rest

theorem onceToChosen [BootWindow] (f : RegFile) (hk : Config (GF := GF) (afterService f))
    (img : Image) (hc : ChosenCode img) (fits : img.fits i.config = true)
    (firmware : BootImage) (rest : IProp GF) :
    let real := i.initial img firmware
    resumeAt (i.hart k) (afterService f) KA.chosen (i.chosenState k img f real rest) ⊢
    resumeAt (i.hart k) (afterService f) (rv_pc% KA.infoSlow [49]) (i.onceState k img f real rest) := by
  have alloc := i.reserveCall (GF := GF) img hc fits firmware
  dsimp only at alloc ⊢
  unfold resumeAt onceState
  iintro HΦ Hc Hclk Hp HT ⟨%r, %hr, Hr, Hg, Ho, He, Hd, Hpool, #Hprev, Hframe⟩
  iapply wpLoop_bupd
  imod alloc $$ Hpool with ⟨#Hcode, Hs, Hro, Hpool⟩
  imodintro
  have hp := Chosen.invoke (i.hart k) hk pa r hr.1 img hc.call
  unfold Chosen.caller resumeAt at hp
  iapply hp
  iframe Hcode Hc Hclk Hp HT Hr Ho
  iintro Hc Hclk Hp HT ⟨%q, %hq, Hr, Ho⟩
  iapply HΦ $$ Hc Hclk Hp HT
  unfold chosenState
  iexists q
  isplit
  · ipureintro
    exact ⟨hq.1, hq.2.trans (congrArg (Chosen.regs pa) hr.2)⟩
  iframe He Hpool Hprev Hcode Hframe
  iapply readyToSearch
  iframe Hr Hg Ho Hs Hro Hd

end M0.Runtime.Input
