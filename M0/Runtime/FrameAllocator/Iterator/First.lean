import M0.Code.Advance
import M0.Runtime.FrameAllocator.Iterator.Load

/-! Select the first nonempty low-pool piece. The second candidate
can be loaded via the indexed buffer or obtained from s2 and s8
when the first candidate is empty. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval Side)
open Take (stack)
open PadIntegral (move branch load core literal)

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

private def doneOps := rv_ops% lowDone
private def lowOps := rv_ops% readLow
private def selectOps := rv_ops% chooseLoaded
private def againOps := rv_ops% lowAgain
private def rightOps := rv_ops% lowRight

def firstDest (side : Option Side) := if side.isSome then cutPC else Start.resumePC

def scanned (s : State) (p : Pair) (k : Side) : State :=
  let r := s.regs.set 16 (position (prev k) <<< 4)
  let q := (r.set 17 (addr (stack+328) k)).set 16 (p.get k).lo
  ⟨(q.set 17 (p.get k).hi).set 23 k.index,s.mem⟩

variable {n j : Nat} {s : State} {p : Pair} {d : Interval} {i : Option Side} {k : Side}

private theorem finished (h : First n j p d i s) :
    Early.run firstPC s lowDone imageBank =
      some (if position i == 2 then Start.resumePC else (rv_next% firstPC [1]),s) := by
  have cmp : bcond .BEQ (s.regs.get 23) (s.regs.get 30) = (position i == 2) := by
    rw [h.index,h.regs.two]
    rfl
  apply Instruction.link (ops := doneOps) (by kernel_rfl)
  unfold doneOps
  erw [branch (dest := Start.resumePC) _ (by decide +kernel) cmp (by kernel_rfl)]
  rfl

private theorem read (h : First n j p d (prev k) s) :
    Early.run firstPC s (lowDone ++ readLow) imageBank =
      some (if (p.get k).nonempty then (rv_next% firstPC [7]) else (rv_next% firstPC [9]),scanned s p k) := by
  have start := finished h
  rw [show (position (prev k) == 2) = false by cases k <;> rfl] at start
  obtain ⟨a,b⟩ := reads _ h.stored k
  have add : s.regs.get 28 + (position (prev k) <<< 4) = addr (stack+328) k := by
    rw [h.regs.first]; rfl
  have step : s.regs.get 23 + 1 = k.index := by rw [h.index,bump]
  have cmp : bcond .BGEU (p.get k).lo (p.get k).hi = !(p.get k).nonempty := rfl
  apply run_chain start
  apply Instruction.link (ops := lowOps) (by kernel_rfl)
  unfold lowOps
  erw [Segment.shl (position (prev k) <<< 4) (by
      change s.regs.get 23 <<< (4 : Nat) = _
      rw [h.index]),
    Segment.add (addr (stack+328) k) (by exact add),Segment.deref a,
    load (op := .ld) (x := (p.get k).hi) b,
    Steps.addi k.index (by exact step),
    branch (dest := (rv_next% firstPC [9])) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  cases (p.get k).nonempty <;> rfl

private theorem picked (h : First n j p d (prev k) s)
    (ok : (p.get k).nonempty = true) :
    ∃ t, Route first firstPC s cutPC t ∧ Chosen n j p d k t ∧
      t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  have input := read h
  rw [ite_eq_left ok] at input
  let u := scanned s p k
  let t := State.mk (u.regs.set 19 k.index) s.mem
  have step : Early.run (rv_next% firstPC [7]) u chooseLoaded imageBank = some (cutPC,t) := by
    apply Instruction.link (ops := selectOps) (by kernel_rfl)
    unfold selectOps
    erw [move k.index,Steps.jump cutPC]
    rfl
  exact ⟨t,((Route.exactRun (run_chain input step)).left lowAgain).left lowRight,
    ⟨h.toStable.replace t h.stored,rfl,rfl,rfl⟩,rfl,rfl⟩

def skippedState (s : State) (p : Pair) (k : Side) : State :=
  ⟨(scanned s p k).regs.set 19 2,s.mem⟩

private theorem skip (h : First n j p d (prev k) s)
    (empty : ¬(p.get k).nonempty = true) :
    Route first firstPC s (if k.index == 2 then Start.resumePC else (rv_next% firstPC [11]))
      (skippedState s p k) := by
  have input := read h
  rw [ite_eq_right empty] at input
  have cmp : bcond .BEQ k.index 2 = (k.index == 2) := rfl
  apply Route.left _ lowRight
  apply Route.append ((Route.exactRun input).left chooseLoaded)
  apply Route.exactRun
  apply Instruction.link (ops := againOps) (by kernel_rfl)
  unfold againOps
  erw [literal 2,branch (dest := Start.resumePC) _ (by decide +kernel)
    (by exact cmp) (by kernel_rfl)]
  rfl

structure FirstOut (n j : Nat) (p : Pair) (d : Interval) (i : Option Side) (s t : State) : Prop where
  row : AtRow t.regs n j
  gp : t.regs.get 3 = s.regs.get 3
  mem : t.mem = s.mem
  found : ∀ k, p.poll i = some k → Chosen n j p d k t

private theorem firstRead (h : First n j p d (prev k) s) :
    ∃ t, Route first firstPC s (firstDest (p.poll (prev k))) t ∧ FirstOut n j p d (prev k) s t := by
  by_cases ok : (p.get k).nonempty = true
  · obtain ⟨t,step,out,mem,gp⟩ := picked h ok
    rw [selected k ok]
    refine ⟨t,step,out.regs,gp,mem,?_⟩
    intro side eq
    rw [selected k ok] at eq
    cases Option.some.inj eq
    exact out
  have step := skip h ok
  rw [skipped k ok]
  cases k
  · let u := skippedState s p .left
    let t := State.mk ((u.regs.set 16 p.right.lo).set 17 p.right.hi) s.mem
    have more : Early.run (rv_next% firstPC [11]) u lowRight imageBank =
        some (firstDest (p.poll (some .left)),t) := by
      have cmp : bcond .BGEU (s.regs.get 18) (s.regs.get 24) = !p.right.nonempty := by
        rw [h.lo,h.hi]; rfl
      apply Instruction.link (ops := rightOps) (by kernel_rfl)
      unfold rightOps
      erw [move p.right.lo (by exact h.lo),move p.right.hi (by exact h.hi),
        branch (dest := Start.resumePC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
      unfold Pair.poll
      cases p.right.nonempty <;> rfl
    have route := step.thenRun (Route.right (lowDone ++ readLow ++ chooseLoaded ++ lowAgain)
      (Route.exactRun more))
    have stable := h.toStable.replace t h.stored
    refine ⟨t,route,stable.regs,rfl,rfl,?_⟩
    intro side eq
    rw [skipped .left ok,Pair.poll] at eq
    split at eq
    · cases Option.some.inj eq
      exact ⟨stable,rfl,rfl,rfl⟩
    contradiction
  refine ⟨_,step,(h.toStable.replace (skippedState s p .right) h.stored).regs,rfl,rfl,?_⟩
  intro side eq
  rw [skipped .right ok] at eq
  contradiction

theorem firstRun (h : First n j p d i s) :
    ∃ t, Route first firstPC s (firstDest (p.poll i)) t ∧ FirstOut n j p d i s t := by
  cases i with
  | none => exact firstRead (k := .left) h
  | some side =>
    cases side
    · exact firstRead (k := .right) h
    exact ⟨s,(((Route.exactRun (finished h)).left readLow).left chooseLoaded |>.left lowAgain).left
      lowRight,h.regs,rfl,rfl,fun _ eq => nomatch eq⟩

end M0.Runtime.FrameAllocator.Iterator
