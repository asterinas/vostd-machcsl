import M0.Runtime.Metadata.Construct.Live

/-! A successful fill advances one page and decrements the count. The
fall-through jump is reached exactly when all frames were processed. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open Scan (Interval)
open PadIntegral (move branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1250000

def advanceOps (q : SegmentKind) : List Instruction :=
  let p := (advancePCAt q)
  [⟨p,p+2,.core (.simple (.add 6 6 5))⟩,
   ⟨p+2,p+4,.core (.simple (.addi 7 7 0xfff))⟩,
   ⟨p+4,p+8,.core (.simple (.add 29 28 5))⟩,
   ⟨p+8,p+10,.core (.simple (.add 12 0 28))⟩,
   ⟨p+10,p+14,.core (.simple (.branch .BNE 7 0 0x1fbe))⟩]

theorem advanceDecoded (q : SegmentKind) : (advanceAt q).map Site.instruction = advanceOps q := by
  cases q <;> kernel_rfl

def advanced (x : Interval) (i : Nat) (s : State) : State :=
  let r := (s.regs.set 6 (frame x (i+1))).set 7 (remaining x (i+1))
  ⟨(r.set 29 (frame x (i+2))).set 12 (frame x (i+1)),s.mem⟩

def nextPC (q : SegmentKind) (x : Interval) (i : Nat) := if length x = i then (leavePCAt q) else (loopPCAt q)

variable {q : SegmentKind} {dst : PAddr} {s : State} {b : BootConfig} {x : Interval} {i : Nat}

theorem advanceRun (valid : SpanOK b x) (lt : i < length x) (h : Claimed q dst x i s.regs) :
    Early.run (advancePCAt q) s (advanceAt q) imageBank = some (nextPC q x (i+1),advanced x i s) := by
  have step : s.regs.get 6 + s.regs.get 5 = frame x (i+1) := by
    rw [h.frameAt,h.page,frameStep]
  have dec : s.regs.get 7 + (-1) = remaining x (i+1) := by rw [h.count,SpanOK.dec lt]
  have ahead : s.regs.get 28 + s.regs.get 5 = frame x (i+2) := by
    rw [h.ahead,h.page,frameStep]
  have cond : (remaining x (i+1) != 0) = !decide (length x = i+1) := by
    change (!(remaining x (i+1) == 0)) = _
    rw [valid.zero lt]
  apply Instruction.link (advanceDecoded q)
  unfold advanceOps
  erw [Segment.add (frame x (i+1)) step,Steps.addi (remaining x (i+1)) (by exact dec),
    Segment.add (frame x (i+2)) (by exact ahead),move (frame x (i+1)) (by exact h.ahead),
    branch (dest := (loopPCAt q)) (!decide (length x = i+1)) (by cases q <;> decide +kernel) (by exact cond)
      (by cases q <;> kernel_rfl)]
  by_cases last : length x = i+1
  · rw [decide_eq_true last,nextPC,ite_eq_left last]
    cases q <;> rfl
  rw [decide_eq_false last,nextPC,ite_eq_right last]
  cases q <;> rfl

theorem advancePost (h : Claimed q dst x i s.regs) : Live q dst x (i+1) (advanced x i s).regs :=
  ⟨⟨⟨h.sp,h.result,h.bound,h.start,h.metaBase,h.table,h.one⟩,h.base,h.page⟩,
    rfl,rfl,rfl,h.sentinel⟩

theorem leaveRun (q : SegmentKind) (s : State) :
    Early.run (leavePCAt q) s (leaveAt q) imageBank = some (ReturnSegment.entryAt q false,s) :=
  by cases q <;> kernel_rfl

end M0.Runtime.Metadata.Construct
