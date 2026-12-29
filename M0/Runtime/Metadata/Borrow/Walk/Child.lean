import M0.Runtime.Metadata.Borrow.Walk.Link
import M0.Runtime.Metadata.Borrow.Dive.Spec

/-! Apply the same nonterminal-level prologue again on the live stack.
The child has its own save slots. Its page begins with 510 invalid entries
whose ownership comes from the loaded image. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Rust.PostFdt (words)
open FrameMeta (metaSP)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {s t u v : State}

theorem descentStack {sp page level : PAddr} {before : State} {slot : Dive.Cell}
    (ptr : s.regs.get 2 = sp) (space : StackSpace s.mem)
    (parent : Post s t) (call : Dive.Descent slot page level before t u) :
    u.regs.get 2 = sp + (-96) ∧ StackSpace u.mem := by
  obtain ⟨sp,stack⟩ := parent.stack space ptr
  rw [← call.mem] at stack
  exact ⟨call.stack.trans sp,stack⟩

theorem childReady (ptr : s.regs.get 2 = metaSP + (-224)) (space : StackSpace s.mem)
    (parent : Post s t) (call : Dive.Post t u) : Ready u := by
  obtain ⟨sp,stack⟩ := descentStack ptr space parent call
  exact readyAt stack sp (by rw [call.level]; decide)

def childCount : Nat := 510

def atPointer (v : State) := Skip.after v Skip.empty childCount

theorem childCursor (call : Dive.Post t u) (walk : Post u v) :
    (atPointer v).regs.get 19 = Walk.cursorAt KA.bootL3 510 ∧
    (atPointer v).regs.get 20 = Walk.cursorAt KA.bootL3 512 ∧
    (atPointer v).regs.get 9 = 2 ∧ (atPointer v).mem = v.mem := by
  obtain ⟨pos,last,_,mem⟩ := Skip.progress v Skip.empty childCount
  have level := walk.nextLevel
  rw [child,call.level] at level
  rw [walk.beginPage,start,call.root] at pos
  rw [walk.endPage,start,call.root] at last
  exact ⟨pos,last,(Skip.keeps v Skip.empty childCount).trans level,mem⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem scanPrefix (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) {page level : PAddr} {before : State} {slot : Dive.Cell}
    (call : Dive.Descent slot page level before t u) (walk : Post u v) (n : Nat)
    (ok : Skip.Positions (page + 0xffff800000000000) page
        (page + 0xffff800000000000 + 4096) n = true := by decide +kernel) :
    path (GF := GF) cpu cfg loadPC
      iprop(v.own cpu ∗ words page n Skip.empty) Skip.rows loadPC
      iprop((Skip.after v Skip.empty n).own cpu ∗ words page n Skip.empty) := by
  have pos := walk.beginPage
  have last := walk.endPage
  rw [start,call.root] at pos last
  have mask : v.regs.get 21 = 1 := by rw [walk.regs]; rfl
  exact Skip.skipEmpty cpu hc bank pos last mask ok

theorem scanChild (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (call : Dive.Post t u) (walk : Post u v) :
    path (GF := GF) cpu cfg loadPC
      iprop(v.own cpu ∗ words KA.bootL3 childCount Skip.empty) Skip.rows loadPC
      iprop((atPointer v).own cpu ∗ words KA.bootL3 childCount Skip.empty) :=
  scanPrefix cpu hc bank call walk childCount

end M0.Runtime.Metadata.Borrow.Walk
