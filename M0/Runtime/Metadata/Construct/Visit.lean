import M0.Runtime.Metadata.Construct.Live

/-! Repeated descriptor lookup. The caller supplies a fresh tracked
frame and the preserved pair of publication words. Both branches to
the range error are discharged before the second LR/SC entry. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (trackedStart)
open Scan (Interval)
open PadIntegral (move load branch literal)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def visitOps (q : SegmentKind) : List Instruction :=
  let p := (loopPCAt q)
  [⟨p,p+4,.load .ld 30 15 q.startImm⟩,
   ⟨p+4,p+6,.core (.simple (.add 28 0 29))⟩,
   ⟨p+6,p+8,.core (.simple (.addi 29 0 0x4))⟩,
   ⟨p+8,p+12,.core (.simple (.branch .BLTU 6 30 0x76))⟩,
   ⟨p+12,p+16,.load .ld 30 14 q.limitImm⟩,
   ⟨p+16,p+20,.core (.simple (.branch .BGEU 6 30 0x6e))⟩,
   ⟨p+20,p+24,.core (.simple (.srli 29 6 0x6))⟩,
   ⟨p+24,p+26,.core (.simple (.add 29 29 9))⟩,
   ⟨p+26,p+30,.core (.simple (.addi 31 29 0x28))⟩]

theorem visitDecoded (q : SegmentKind) : (visitAt q).map Site.instruction = visitOps q := by
  cases q <;> kernel_rfl

def located (b : BootConfig) (x : Interval) (i : Nat) (s : State) : State :=
  let a := frame x i
  let r := ((s.regs.set 30 (trackedStart b)).set 28 (frame x (i+1))).set 29 4
  let t := ((r.set 30 b.limit).set 29 (a >>> 6)).set 29 (Unused.cursor a)
  ⟨t.set 31 (Slot.va a 5),s.mem⟩

variable {q : SegmentKind} {dst : PAddr} {s t : State} {b : BootConfig} {x : Interval} {i : Nat}

theorem visitRun (h : Live q dst x i s.regs) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b (frame x i)) :
    Early.run (loopPCAt q) s (visitAt q) imageBank = some (Claim.entryAt q .next,located b x i s) := by
  have lower : bcond .BLTU (s.regs.get 6) (trackedStart b) = false := by
    rw [h.frameAt]
    simp [bcond,BitVec.ult_eq_decide]
    exact f.lower
  have upper : bcond .BGEU (s.regs.get 6) b.limit = false := by
    rw [h.frameAt]
    simp [bcond,BitVec.ult_eq_decide]
    exact f.upper
  have delta : s.regs.get 6 >>> 6 = frame x i >>> 6 := by rw [h.frameAt]
  have ptr : (frame x i >>> 6) + s.regs.get 9 = Unused.cursor (frame x i) := by
    rw [h.metaBase]
    rfl
  apply Instruction.link (visitDecoded q)
  unfold visitOps
  erw [load (op := .ld) (x := trackedStart b) (Unused.lowerRead q pub)
      (by exact congrArg (·+q.startImm.signExtend 64) h.start),
    move (frame x (i+1)) (by exact h.ahead),literal 4,
    branch (dest := (loopPCAt q)+126) false (by cases q <;> decide +kernel) (by exact lower) (by cases q <;> kernel_rfl),
    load (op := .ld) (x := b.limit) (Unused.upperRead q pub)
      (by exact congrArg (·+q.limitImm.signExtend 64) h.bound),
    branch (dest := (loopPCAt q)+126) false (by cases q <;> decide +kernel) (by exact upper) (by cases q <;> kernel_rfl),
    Segment.shr (frame x i >>> 6) (by exact delta),
    Segment.add (Unused.cursor (frame x i)) (by exact ptr),Steps.addi (Slot.va (frame x i) 5)]
  cases q <;> rfl

theorem claimReady (h : Live q dst x i s.regs) (f : Slot.Frame b (frame x i))
    (cell : Slot.Cell b s.mem (frame x i)) :
    Fill.ReadyAt q .next b (located b x i s) (frame x i) :=
  ⟨f,cell,rfl,h.sentinel,rfl,fun _ => h.table,fun _ => h.one⟩

theorem claimPost (h : Live q dst x i s.regs)
    (claim : Fill.PostAt q .next b (located b x i s) t (frame x i)) :
    Claimed q dst x i t.regs ∧ t.regs.get 3 = s.regs.get 3 := by
  rw [claim.regs]
  exact ⟨⟨⟨⟨h.sp,h.result,h.bound,h.start,h.metaBase,h.table,h.one⟩,h.base,h.page⟩,
    h.frameAt,h.count,rfl,h.sentinel⟩,rfl⟩

end M0.Runtime.Metadata.Construct
