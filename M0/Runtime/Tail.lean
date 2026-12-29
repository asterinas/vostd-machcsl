import M0.DeviceTree.ChosenBoot
import M0.Runtime.TailReserve
import M0.Runtime.TailMemoryCache

/-! Continue from the exact register and memory state at find_node.
The endpoint is a PC and an executable observation. No trace, branch
outcome or intermediate machine state is supplied by the caller. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

structure ProgramCode [platform : Board] (img : Image) (p : Replay.Program) : Prop extends FindCode img where
  instructions : codeOK img p.rows = true
  layoutTail : img.codeLayout p.rows = true
  available : Input.fresh p.rows = true
  below : (pcs p.rows).all (fun a => decide (a.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true
  covered : (pcs p.rows).all (fun a => decide (kernelWindow.contains a 4)) = true

theorem ProgramCode.onBoard {source : Board} [platform : Board] [BootWindow]
    {img : Image} {p : Replay.Program} (h : @ProgramCode source img p) : ProgramCode img p := by
  obtain ⟨prev, ok, layout, available, below, covered⟩ := h
  exact ⟨FindCode.onBoard prev, ok, moveCode layout covered, available, below, covered⟩

/-- Number of blocks on the successful path, excluding failed SC attempts.
The PC and the observation are both checked after execution. -/
structure Goal where
  blocks : Nat
  pc : PAddr
  observe : Early.State → Bool

namespace Input
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def handoffFile : RegFile :=
  let cpu := i.hart k
  Reset.landAt (bootHid cpu) pa (bootLand cpu)

def tailStart (img : Image) (f : RegFile) : Early.State :=
  let r := atChosen pa dt f
  ⟨Find.regs pa dt r, i.tailMem k img f r (firstRegs f)⟩

def accepts (img : Image) (p : Replay.Program) (goal : Goal) : Bool :=
  match p.executeCached i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) goal.blocks with
  | some (pc, s) => pc == goal.pc && goal.observe s
  | none => false

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def tailPoint (img : Image) (p : Replay.Program) (goal : Goal) : Checkpoint GF where
  pc := goal.pc
  state f real rest := iprop%
    ∃ t, ⌜goal.observe t = true ∧
      p.run i.config.ram KA.nodeFind (i.tailStart k img f) goal.blocks = some (goal.pc, t)⌝ ∗
      t.own (i.hart k) ∗ real.pool (i.tailPool.takeRows p.rows).free ∗
      windows img p.rows ∗ i.tailFrame k img f rest

theorem runTo [BootWindow] (img : Image) (p : Replay.Program) (goal : Goal)
    (hc : ProgramCode img p) (fits : img.fits i.config = true)
    (ok : i.tailOK img = true) (accept : i.accepts k img p goal = true)
    (f : RegFile) (hf : i.tailStart k img f = i.tailStart k img (i.handoffFile k)) (hk : Config (GF := GF) (afterService f))
    (firmware : BootImage) (rest : IProp GF) :
    let real := i.initial img firmware
    resumeAt (i.hart k) (afterService f) goal.pc ((i.tailPoint k img p goal).state f real rest) ⊢
    resumeAt (i.hart k) (afterService f) KA.nodeFind (i.findState k img f real rest) := by
  unfold accepts at accept
  rw [← hf, Replay.Program.executeCached_eq] at accept
  cases hr : p.run i.config.ram KA.nodeFind (i.tailStart k img f) goal.blocks with
  | none => simp [hr] at accept
  | some pair =>
    obtain ⟨pc, t⟩ := pair
    simp only [hr, Bool.and_eq_true, beq_iff_eq] at accept
    obtain ⟨rfl, observed⟩ := accept
    have exec := p.sound (i.hart k) hk i.supported.bank hr img hc.instructions
    have mem := i.tailMemory (GF := GF) k img hc.toParser fits ok f firmware rest
    have alloc := i.tailReserve (GF := GF) k img fits hc.toParser hc.layoutTail
      hc.available hc.below f firmware rest
    dsimp only at mem alloc ⊢
    unfold resumeAt at exec ⊢
    iintro HΦ Hc Hclk Hp HT H
    icases mem $$ H with ⟨%r, %old, %inputs, Hs, Hpool, Hframe⟩
    obtain ⟨_, _, _, rfl, rfl⟩ := inputs
    iapply wpLoop_bupd
    imod alloc $$ [Hpool Hframe] with ⟨#Hcode, Hpool, Hframe⟩
    · iframe Hpool Hframe
    imodintro
    unfold tailStart at exec
    dsimp only at exec
    iapply exec
    iframe Hcode Hc Hclk Hp HT Hs
    iintro Hc Hclk Hp HT Ht
    iapply HΦ $$ Hc Hclk Hp HT
    unfold tailPoint
    dsimp only
    iexists t
    isplit
    · ipureintro
      exact ⟨observed, hr⟩
    iframe Ht Hpool Hcode Hframe

end Input
end M0.Runtime
