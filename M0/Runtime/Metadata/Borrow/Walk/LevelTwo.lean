import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Dive.Link

/-! Reuse the prologue on the level-two page. The walker skips
entry zero, reads the active high leaf in entry one, then passes
the empty entries through slot 510. Entry 511 is the last iteration. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Rust.PostFdt (words)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s t u : State}

def atLeaf (t : State) := Skip.after t Skip.empty 1
def pastLeaf (t : State) := Skip.advance (atLeaf t) Dive.Cell.leaf.word
def atLast (t : State) := Skip.after (pastLeaf t) Skip.empty 509

theorem keepLast (t : State) {k : BitVec 5}
    (hx : k ≠ 10 := by decide) (hy : k ≠ 11 := by decide) (hz : k ≠ 19 := by decide) :
    (atLast t).regs.get k = t.regs.get k := by
  rw [atLast,Skip.keeps _ _ _ hx hy hz,pastLeaf,Skip.advanceKeeps _ _ hx hy hz,
    atLeaf,Skip.keeps _ _ _ hx hy hz]

private theorem page (second : Dive.Second u s) (walk : Post s t) :
    t.regs.get 19 = Walk.cursorAt KA.bootL2 0 ∧ t.regs.get 20 = Walk.cursorAt KA.bootL2 512 ∧
      t.regs.get 21 = 1 := by
  have pos := walk.beginPage
  have last := walk.endPage
  rw [start,second.root] at pos last
  exact ⟨pos,last,by rw [walk.regs]; rfl⟩

private theorem afterLeaf (second : Dive.Second u s) (walk : Post s t) :
    (pastLeaf t).regs.get 19 = Walk.cursorAt KA.bootL2 2 := by
  change t.regs.get 19 + 8 + 8 = _
  rw [(page second walk).1]
  decide +kernel

theorem lastCursor (second : Dive.Second u s) (walk : Post s t) :
    (atLast t).regs.get 19 = Walk.cursorAt KA.bootL2 511 ∧
    (atLast t).regs.get 20 = Walk.cursorAt KA.bootL2 512 ∧
    (atLast t).regs.get 9 = 1 ∧ (atLast t).mem = t.mem := by
  obtain ⟨pos,_,_,mem⟩ := Skip.progress (pastLeaf t) Skip.empty 509
  rw [afterLeaf second walk] at pos
  have level := walk.nextLevel
  rw [child,second.level] at level
  exact ⟨pos,(keepLast t).trans (page second walk).2.1,(keepLast t).trans level,mem⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem scanLeaf (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (second : Dive.Second u s) (walk : Post s t) :
    path (GF := GF) cpu cfg loadPC ((atLeaf t).own cpu) Skip.rows loadPC
      ((pastLeaf t).own cpu) := by
  obtain ⟨pos,last,one⟩ := page second walk
  have addr : (atLeaf t).regs.get 19 = Dive.Cell.leaf.va := by
    change t.regs.get 19 + 8 = _
    rw [pos]
    decide +kernel
  have last' : (atLeaf t).regs.get 20 = Walk.cursorAt KA.bootL2 512 := last
  have load := Dive.readPointer cpu hc .leaf loadPC (rv_next% loadPC [1]) 10 19 (by decide)
    (atLeaf t).regs addr (owns (atLeaf t).mem)
  refine Skip.sharedLeaf cpu hc bank ⟨?_,one,by decide +kernel,?_⟩ load
  · rw [addr]
    decide +kernel
  rw [addr,last']
  decide +kernel

theorem scanSecond (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (second : Dive.Second u s) (walk : Post s t) :
    path (GF := GF) cpu cfg loadPC
      iprop(t.own cpu ∗ words KA.bootL2 1 Skip.empty ∗ words (KA.bootL2+16) 509 Skip.empty)
      Skip.rows loadPC
      iprop((atLast t).own cpu ∗ words KA.bootL2 1 Skip.empty ∗ words (KA.bootL2+16) 509 Skip.empty) := by
  have first := scanPrefix cpu hc bank second walk 1
  have leaf := scanLeaf cpu hc bank second walk
  have tail : path (GF := GF) cpu cfg loadPC
      iprop((pastLeaf t).own cpu ∗ words (KA.bootL2+16) 509 Skip.empty) Skip.rows loadPC
      iprop((atLast t).own cpu ∗ words (KA.bootL2+16) 509 Skip.empty) :=
    Skip.skipEmpty cpu hc bank (afterLeaf second walk) (stop := Walk.cursorAt KA.bootL2 512)
      (page second walk).2.1 (page second walk).2.2 (by decide +kernel)
  have head := (first.reuse (leaf.frame _)).frame (words (KA.bootL2+16) 509 Skip.empty)
  have rest := tail.frame (words KA.bootL2 1 Skip.empty)
  refine (head.reuse (rest.consequence ?_ .rfl)).consequence ?_ ?_
  · iintro ⟨⟨Ht,Hfirst⟩,Hrest⟩
    iframe Ht Hfirst Hrest
  · iintro ⟨Ht,Hfirst,Hrest⟩
    iframe Ht Hfirst Hrest
  iintro ⟨⟨Ht,Hrest⟩,Hfirst⟩
  iframe Ht Hfirst Hrest

end M0.Runtime.Metadata.Borrow.Walk
