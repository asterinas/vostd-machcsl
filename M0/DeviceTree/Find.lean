import M0.DeviceTree.FindArgs

/-! Allocate only the additional code windows. The stack and the FDT
belong to the caller, and the search descriptor uses the live header. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt M0.Early

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

structure FindCode [platform : Board] (img : Image) : Prop extends ChosenCode img where
  find : codeOK img Find.code = true
  layoutFind : img.codeLayout Find.code = true
  key : Find.key img = Fdt.ascii "/chosen"

theorem FindCode.onBoard {source : Board} [platform : Board] [BootWindow] {img : Image}
    (h : @FindCode source img) : FindCode img := by
  obtain ⟨base, checked, layout, key⟩ := h
  exact ⟨ChosenCode.onBoard base, checked, moveCode layout (by decide +kernel), key⟩

namespace Input
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [CurCtx] in
theorem findFree {img : Image} (hc : Parser img) (fits : img.fits i.config = true) :
    (afterCall (onceRAM pa dt).takePostFdt).rowsOK Find.code = true := by
  have h := ((i.keepImage hc fits).takeRows rows).takeSlots stackSlots
  have h' := (h.takeRows Chosen.code).takeRange initStackPA initStackSize
  exact (h'.takeRange initRoPA initRoSize).rowsOK Find.code (by decide +kernel)

def findState (img : Image) (f : RegFile) (real : BootImage) (rest : IProp GF) : IProp GF := iprop%
  ∃ r, ⌜Chosen.Args pa r ∧ Find.Args img pa dt r ∧ r = atChosen pa dt f⌝ ∗
    State.own (i.hart k) (Find.result img pa dt r) ∗ status earlyPA 1 ∗
    real.pool ((afterCall (onceRAM pa dt).takePostFdt).takeRows Find.code).free ∗
    windows img rows ∗ windows img Chosen.code ∗ windows img Find.code ∗
    ∃ old, ⌜Sbi.LiveAt (bootHid (i.hart k)) pa old ∧ old = firstRegs f⌝ ∗ i.onceFrame k f old rest

theorem chosenToFind [BootWindow] (f : RegFile) (hk : Config (GF := GF) (afterService f))
    (img : Image) (hc : FindCode img) (fits : img.fits i.config = true)
    (firmware : BootImage) (rest : IProp GF) :
    let real := i.initial img firmware
    resumeAt (i.hart k) (afterService f) KA.nodeFind (i.findState k img f real rest) ⊢
    resumeAt (i.hart k) (afterService f) KA.chosen (i.chosenState k img f real rest) := by
  have alloc := img.reserve_code (GF := GF) (i.loaded img firmware fits) _ _ hc.layoutFind
    (i.findFree hc.toParser fits)
  dsimp only
  unfold resumeAt chosenState
  iintro HΦ Hc Hclk Hp HT ⟨%r, %hr, Hstate, He, Hpool, #Hprev, #Hcall, Hframe⟩
  iapply wpLoop_bupd
  imod alloc $$ Hpool with ⟨#Hcode, Hpool⟩
  imodintro
  have exec := Early.run_pathIn BootWindow.covered (i.hart k) _ hk _ _ _ _ _ (Find.run i img r hr.1)
  have hp := exec img hc.find
  unfold resumeAt at hp
  iapply hp
  unfold Find.code at *
  iframe Hcode Hc Hclk Hp HT Hstate
  iintro Hc Hclk Hp HT Hstate
  iapply HΦ $$ Hc Hclk Hp HT
  unfold findState Find.code
  iexists r
  isplit
  · ipureintro
    exact ⟨hr.1, Find.args i img hc.key r hr.1, hr.2⟩
  iframe Hstate He Hpool Hprev Hcall Hcode Hframe

end Input
end M0.Runtime
