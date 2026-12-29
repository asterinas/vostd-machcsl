import M0.Code.Advance
import M0.Runtime.FrameAllocator.Iterator.Load

/-! Select a high-pool piece. An exhausted inner buffer immediately
resumes the outer selector. The fall-through for an empty left piece
uses the right endpoints held in s10 and s11. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval Side)
open Take (stack)
open PadIntegral (move branch load literal)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

private def testOps := rv_ops% testEnd
private def highOps := rv_ops% readHigh
private def retryOps := rv_ops% again
private def compareOps := rv_ops% compare
private def forwardOps := rv_ops% jumpRight

structure SecondOut (n j : Nat) (p : Pair) (d : Interval) (k : Side) (i : Option Side)
    (s t : State) : Prop where
  more : First n j p d (some k) t
  gp : t.regs.get 3 = s.regs.get 3
  mem : t.mem = s.mem
  found : ∀ l, (nested p d k).poll i = some l → Selected n j p d k l i t

def tested (s : State) : State := ⟨s.regs.set 15 2,s.mem⟩

def checked (s : State) (q : Pair) (l : Side) : State :=
  let r := (s.regs.set 15 (position (prev l) <<< 4)).set 15 (addr (stack+216) l)
  ⟨((r.set 16 (q.get l).lo).set 17 (q.get l).hi).set 8 l.index,s.mem⟩

def retried (s : State) (q : Pair) (l : Side) : State :=
  ⟨((checked s q l).regs.set 15 2).set 21 2,s.mem⟩

variable {n j : Nat} {s : State} {p : Pair} {d : Interval} {i : Option Side} {k l : Side}

private theorem done (h : Inner n j p d k i s) :
    Early.run secondPC s (pick ++ testEnd) imageBank =
      some (if position i == 2 then firstPC else (rv_next% secondPC [4]),tested s) := by
  have cmp : bcond .BEQ (s.regs.get 8) 2 = (position i == 2) := by rw [h.index]; rfl
  apply run_chain (pickRun true h.active)
  apply Instruction.link (ops := testOps) (by kernel_rfl)
  unfold testOps
  erw [literal 2,branch (dest := firstPC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl),
    RegMap.set_set_same]
  rfl

private theorem peekHigh (h : Inner n j p d k (prev l) s) :
    Early.run secondPC s (pick ++ testEnd ++ readHigh) imageBank =
      some (if ((nested p d k).get l).nonempty then sendPC else (rv_next% secondPC [10]),
        checked s (nested p d k) l) := by
  have start := done h
  rw [show (position (prev l) == 2) = false by cases l <;> rfl] at start
  obtain ⟨a,b⟩ := reads _ h.buffered l
  have add : (position (prev l) <<< 4) + s.regs.get 7 = addr (stack+216) l := by
    rw [h.regs.second,BitVec.add_comm]; rfl
  have step : s.regs.get 8 + 1 = l.index := by rw [h.index,bump]
  let x := (nested p d k).get l
  have cmp : bcond .BLTU x.lo x.hi = x.nonempty := rfl
  apply run_chain start
  apply Instruction.link (ops := highOps) (by kernel_rfl)
  unfold highOps
  erw [Segment.shl (position (prev l) <<< 4) (by
      change s.regs.get 8 <<< (4 : Nat) = _
      rw [h.index]),
    Segment.add (addr (stack+216) l) (by exact add),Segment.deref a,
    load (op := .ld) (x := x.hi) b,
    Steps.addi l.index (by exact step),
    branch (dest := sendPC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  erw [RegMap.set_set_same s.regs]
  rfl

private theorem emptyHigh (h : Inner n j p d k (prev l) s)
    (empty : ¬((nested p d k).get l).nonempty = true) :
    Route (pick ++ testEnd ++ readHigh ++ again) secondPC s
      (if l.index == 2 then firstPC else (rv_next% secondPC [13])) (retried s (nested p d k) l) := by
  have head := peekHigh h
  rw [ite_eq_right empty] at head
  have cmp : bcond .BEQ l.index 2 = (l.index == 2) := rfl
  apply Route.exactRun
  apply run_chain head
  apply Instruction.link (ops := retryOps) (by kernel_rfl)
  unfold retryOps
  erw [literal 2,literal 2,branch (dest := firstPC) _ (by decide +kernel) (by exact cmp)
    (by kernel_rfl)]
  rfl

private theorem fallbackRun (h : Inner n j p d k (prev .left) s) :
    Route (compare ++ jumpRight) (rv_next% secondPC [13]) (retried s (nested p d k) .left)
      (secondDest none ((nested p d k).poll (some .left))) (retried s (nested p d k) .left) := by
  let t := retried s (nested p d k) .left
  have cmp : bcond .BGEU (s.regs.get 26) (s.regs.get 27) =
      !(nested p d k).right.nonempty := by rw [h.rightLo,h.rightHi]; rfl
  have step : Early.run (rv_next% secondPC [13]) t compare imageBank =
      some (if (nested p d k).right.nonempty then (rv_next% secondPC [14]) else firstPC,t) := by
    apply Instruction.link (ops := compareOps) (by kernel_rfl)
    unfold compareOps
    erw [branch (dest := firstPC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
    cases (nested p d k).right.nonempty <;> rfl
  rw [Pair.poll]
  cases eq : (nested p d k).right.nonempty
  · rw [eq] at step
    exact (Route.exactRun step).left jumpRight
  rw [eq] at step
  apply Route.exactRun
  apply run_chain step
  apply Instruction.link (ops := forwardOps) (by kernel_rfl)
  unfold forwardOps
  erw [Steps.jump backupPC]
  rfl

private theorem search (h : Inner n j p d k (prev l) s) :
    ∃ t, Route second secondPC s (secondDest (prev l) ((nested p d k).poll (prev l))) t ∧
      SecondOut n j p d k (prev l) s t := by
  by_cases ok : ((nested p d k).get l).nonempty = true
  · have route := peekHigh h
    rw [ite_eq_left ok] at route
    have stable := h.toStable.replace (checked s (nested p d k) l) h.stored
    have eq : secondDest (prev l) ((nested p d k).poll (prev l)) = sendPC := by
      rw [selected l ok]
      cases l <;> rfl
    rw [eq]
    refine ⟨_,(((Route.exactRun route).left again).left compare).left jumpRight,
      ⟨stable,h.outer⟩,rfl,rfl,?_⟩
    intro x hit
    rw [selected l ok] at hit
    cases Option.some.inj hit
    cases l <;> exact ⟨stable,h.outer,h.buffered,h.rightLo,h.rightHi,rfl,rfl,rfl⟩
  have route := emptyHigh h ok
  have stable := h.toStable.replace (retried s (nested p d k) l) h.stored
  rw [skipped l ok]
  cases l
  · unfold second
    rw [List.append_assoc (pick ++ testEnd ++ readHigh ++ again)]
    refine ⟨_,route.append (fallbackRun h),⟨stable,h.outer⟩,rfl,rfl,?_⟩
    intro x hit
    rw [skipped .left ok,Pair.poll] at hit
    split at hit
    · cases Option.some.inj hit
      exact ⟨stable,h.outer,h.buffered,h.rightLo,h.rightHi,rfl,h.rightLo,h.rightHi⟩
    contradiction
  refine ⟨_,(route.left compare).left jumpRight,⟨stable,h.outer⟩,rfl,rfl,?_⟩
  intro x hit
  rw [skipped .right ok] at hit
  contradiction

theorem secondRun (h : Inner n j p d k i s) :
    ∃ t, Route second secondPC s (secondDest i ((nested p d k).poll i)) t ∧
      SecondOut n j p d k i s t := by
  cases i with
  | none => exact search (l := .left) h
  | some side =>
    cases side
    · exact search (l := .right) h
    have route := (((Route.exactRun (done h)).left readHigh).left again).left compare
    exact ⟨_,route.left jumpRight,⟨h.toStable.replace (tested s) h.stored,h.outer⟩,rfl,rfl,
      fun _ eq => nomatch eq⟩

end M0.Runtime.FrameAllocator.Iterator
