import M0.Runtime.Metadata.Borrow.Choose.Scan

/-! Root stores the selected cursor address before the comparison.
Later levels delay this until the successful edge. In all cases the
same condition on the final byte selects the correct pool. -/
namespace M0.Runtime.Metadata.Borrow.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare M0.Allocator
open Allocation (imageBank)
open Reserve (Level)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def selectedPC (l : Level) (k : Lane) :=
  if wide l then commitPC l else
    match k with
    | .low => commitPC l - 4
    | .high => highPC l + 24

def shortPC (l : Level) : Lane → PAddr
  | .low => highPC l
  | .high => failurePC

def cmpPC (l : Level) (k : Lane) := startPC l k + (if wide l then 24 else 20)
def cmpTarget (l : Level) : Lane → PAddr
  | .low => selectedPC l .low
  | .high => failurePC

def sense : Lane → bop
  | .low => .BLTU
  | .high => .BGEU

def chooseOp (l : Level) (k : Lane) : Instruction :=
  let p := cmpPC l k
  ⟨p,p+4,.core (.simple (.branch (sense k) (endReg (wide l)) (limitReg (wide l))
    (rel p (cmpTarget l k))))⟩

def addressOp (p : PAddr) (k : Lane) : Instruction :=
  ⟨p,p+4,.core (.simple (.addi 11 21 (tailOff k)))⟩

def tailOps (l : Level) (k : Lane) :=
  if wide l then [addressOp (startPC l k + 20) k,chooseOp l k] else [chooseOp l k]

def addressed (r : RegMap) (l : Level) (k : Lane) :=
  if wide l then r.set 11 (cell k) else r

def tested (l : Level) (k : Lane) (c : Cursor) (s : State) : State :=
  ⟨addressed (scanned s.regs c (wide l)) l k,s.mem⟩

def selected (l : Level) (k : Lane) (c : Cursor) (s : State) : State :=
  ⟨(scanned s.regs c (wide l)).set 11 (cell k),s.mem⟩

variable {s : State} {c : Cursor} {k : Lane} {l : Level}

theorem testedKeep (s : State) (l : Level) (k : Lane) (c : Cursor) :
    Keeps s.regs (tested l k c s).regs := by
  have h := stable s.regs c (wide l)
  unfold tested addressed
  split
  · exact h.set 11 _
  exact h

theorem selectedKeep (s : State) (l : Level) (k : Lane) (c : Cursor) :
    Keeps s.regs (selected l k c s).regs :=
  (stable s.regs c (wide l)).set 11 _

private theorem setAddress {p : PAddr} {r : RegMap} {m : Memory} {ops : List Instruction}
    (k : Lane) (base : r.get 21 = KA.allocator) :
    execute imageBank p ⟨r,m⟩ (addressOp p k::ops) =
      execute imageBank (p+4) ⟨r.set 11 (cell k),m⟩ ops := by
  unfold addressOp
  apply PadIntegral.core
  simp only [Action.compute,computeSimple,applyWord_eq,base]
  rfl

private theorem prepare (l : Level) (h : CanTest s k c) :
    execute imageBank (startPC l k+20) ⟨scanned s.regs c (wide l),s.mem⟩ (tailOps l k) =
      execute imageBank (cmpPC l k) (tested l k c s) [chooseOp l k] := by
  have base := (stable s.regs c (wide l) 21 (by decide)).trans h.alloc
  unfold tailOps cmpPC tested addressed
  cases he : wide l
  · rfl
  rw [he] at base
  simp only [ite_true]
  rw [setAddress k base,BitVec.add_assoc]
  rfl

private def taken (k : Lane) (ok : Bool) :=
  match k with
  | .low => ok
  | .high => !ok

private theorem decision (l : Level) (h : CanTest s k c) :
    Early.run (startPC l k+20) ⟨scanned s.regs c (wide l),s.mem⟩
      ((checks l k).drop 7) imageBank =
    some ((if fits c then selectedPC l k else shortPC l k),tested l k c s) := by
  have fitsEq : (c.tail+4095).ult c.limit = fits c := by
    apply Bool.eq_iff_iff.mpr
    rw [fits,decide_eq_true_eq]
    exact h.range.aligned.fits _
  have cond : bcond (sense k) ((tested l k c s).regs.get (endReg (wide l)))
      ((tested l k c s).regs.get (limitReg (wide l))) = taken k (fits c) := by
    rw [← fitsEq]
    cases l <;> cases k <;> rfl
  apply Instruction.link (ops := tailOps l k) (by cases l <;> cases k <;> kernel_rfl)
  rw [prepare l h]
  unfold chooseOp
  erw [PadIntegral.branch (dest := cmpTarget l k) (taken k (fits c))
    (by cases l <;> cases k <;> decide +kernel) (by exact cond)
    (by cases l <;> cases k <;> kernel_rfl) (by cases l <;> decide)]
  cases fits c <;> cases l <;> cases k <;> kernel_rfl

theorem test (l : Level) (h : CanTest s k c) :
    Early.run (startPC l k) s (checks l k) imageBank =
      some ((if fits c then selectedPC l k else shortPC l k),tested l k c s) := by
  have path := Early.run_chain (scan l h) (decision l h)
  rw [List.take_append_drop] at path
  exact path

private def jumpOps (l : Level) (k : Lane) : List Instruction :=
  let p := selectedPC l k
  if wide l then [] else
    addressOp p k :: match k with
    | .low => []
    | .high => [⟨p+4,p+6,.jump 0 ((commitPC l - (p+4)).setWidth 21)⟩]

theorem finishRun (l : Level) (h : CanTest s k c) :
    Early.run (selectedPC l k) (tested l k c s) (finish l k) imageBank =
      some (commitPC l,selected l k c s) := by
  have base := (testedKeep s l k c 21 (by decide)).trans h.alloc
  apply Instruction.link (ops := jumpOps l k) (by cases l <;> cases k <;> kernel_rfl)
  by_cases regular : wide l = true
  · simp only [jumpOps,regular,ite_true,Instruction.execute,selectedPC,tested,selected,addressed]
  simp only [jumpOps,ite_eq_right regular]
  erw [setAddress k base]
  cases l <;> cases k <;> first | contradiction | kernel_rfl

end M0.Runtime.Metadata.Borrow.Choose
