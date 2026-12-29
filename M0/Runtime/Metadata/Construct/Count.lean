import M0.Runtime.Metadata.Construct.Live

/-! Recover the first physical address by shifting the descriptor
pointer left and adding 2^51. For aligned endpoints the ceiling term is
zero, so subtracting one counts exactly the remaining frames. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open Scan (Interval)
open PadIntegral (core branch literal)
open Steps (sub addi alu)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

def countOps (q : SegmentKind) : List Instruction :=
  let p := (startPCAt q)
  [⟨p,p+4,.core (.simple (.sub 6 12 11))⟩,
   ⟨p+4,p+6,.core (.simple (.and 12 12 13))⟩,
   ⟨p+6,p+10,.alu 12 (.sltu 0 12)⟩,
   ⟨p+10,p+14,.core (.simple (.srli 6 6 0xc))⟩,
   ⟨p+14,p+18,.core (.simple (.slli 19 5 0x6))⟩,
   ⟨p+18,p+20,.core (.simple (.lui 5 0x1))⟩,
   ⟨p+20,p+24,.core (.simple (.slli 28 5 0x27))⟩,
   ⟨p+24,p+26,.core (.simple (.add 12 12 6))⟩,
   ⟨p+26,p+30,.core (.simple (.add 6 19 5))⟩,
   ⟨p+30,p+34,.core (.simple (.addi 7 12 0xfff))⟩,
   ⟨p+34,p+36,.store .sd 2 29 0x0⟩,
   ⟨p+36,p+38,.core (.simple (.add 19 19 29))⟩,
   ⟨p+38,p+42,.core (.simple (.add 12 6 28))⟩,
   ⟨p+42,p+46,.core (.simple (.branch .BEQ 7 0 0x6c))⟩]

theorem countDecoded (q : SegmentKind) : (countAt q).map Site.instruction = countOps q := by
  cases q <;> kernel_rfl

def moreOps (q : SegmentKind) : List Instruction :=
  let p := (morePCAt q)
  [⟨p,p+4,.core (.simple (.add 6 11 5))⟩,
   ⟨p+4,p+6,.core (.simple (.lui 29 0x2))⟩,
   ⟨p+6,p+8,.core (.simple (.add 29 29 11))⟩,
   ⟨p+8,p+10,.core (.simple (.addi 11 0 0xfff))⟩]

theorem moreDecoded (q : SegmentKind) : (moreAt q).map Site.instruction = moreOps q := by
  cases q <;> kernel_rfl

def shifted (x : Interval) := Unused.cursor x.lo <<< 6

def counted (x : Interval) (s : State) : State :=
  let r := (((s.regs.set 6 (x.hi-x.lo)).set 12 0).set 12 0).set 6 (remaining x 0)
  let t := (((r.set 19 (shifted x)).set 5 4096).set 28 Fill.increment).set 12 (remaining x 0)
  let u := (t.set 6 (shifted x+4096)).set 7 (remaining x 1)
  ⟨(u.set 19 x.lo).set 12 (frame x 1),put (physical Unused.sp) 8 Fill.increment s.mem⟩

def headPC (q : SegmentKind) (x : Interval) := if length x = 1 then (ReturnSegment.movePCAt q) else (morePCAt q)

def entered (x : Interval) (s : State) : State :=
  ⟨(((s.regs.set 6 (frame x 1)).set 29 8192).set 29 (frame x 2)).set 11 (-1),s.mem⟩

variable {q : SegmentKind} {dst : PAddr} {s : State} {b : BootConfig} {x : Interval}

theorem countRun (valid : SpanOK b x) (h : First q dst x s) :
    Early.run (startPCAt q) s (countAt q) imageBank = some (headPC q x,counted x s) := by
  have distance : s.regs.get 12 - s.regs.get 11 = x.hi - x.lo := by rw [h.hi,h.lo]
  have rounded : s.regs.get 12 &&& s.regs.get 13 = 0 := by
    rw [h.hi,h.mask]; exact Unused.pageBits valid.hiAligned
  have shr : (x.hi - x.lo) >>> 12 = remaining x 0 := valid.countValue
  have shl : s.regs.get 5 <<< 6 = shifted x := by rw [h.descriptor]; rfl
  have zero : (0 : PAddr) + remaining x 0 = remaining x 0 := BitVec.zero_add _
  have left : remaining x 0 + (-1) = remaining x 1 := SpanOK.dec valid.positive
  have recovered : shifted x + s.regs.get 29 = x.lo := by rw [h.increment]; exact valid.inverse
  have top : shifted x + 4096 + Fill.increment = frame x 1 := by
    rw [BitVec.add_assoc,BitVec.add_comm (4096 : PAddr),← BitVec.add_assoc]
    change (Unused.cursor x.lo <<< 6) + Fill.increment + 4096 = _
    rw [valid.inverse]
    rfl
  have slot := StackStores.ready [(Unused.sp,Fill.increment)] h.space
  have done : (remaining x 1 == 0) = decide (length x = 1) := valid.zero valid.positive

  apply Instruction.link (countDecoded q)
  unfold countOps
  erw [sub (x.hi-x.lo) distance,Segment.mask 0 (by exact rounded),
    alu 0 (by rfl),Segment.shr (remaining x 0) (by exact shr),
    Segment.shl (shifted x) (by exact shl),core 5 4096,
    Segment.shl Fill.increment (by cases q <;> kernel_rfl),
    Segment.add (remaining x 0) (by exact zero),Segment.add (shifted x+4096),
    addi (remaining x 1) (by exact left),
    Segment.save slot (by change s.regs.get 2 + 0#64 = _; rw [BitVec.add_zero,h.sp])
      (by exact h.increment),
    Segment.add x.lo (by exact recovered),Segment.add (frame x 1) (by exact top),
    branch (dest := (ReturnSegment.movePCAt q)) (decide (length x = 1)) (by cases q <;> decide +kernel)
      (by exact done) (by cases q <;> kernel_rfl)]
  simp only [decide_eq_true_eq]
  cases q <;> rfl

theorem countPost (h : First q dst x s) : Counted q dst x (counted x s).regs :=
  ⟨⟨⟨h.sp,h.result,h.bound,h.start,h.metaBase,h.table,h.one⟩,rfl,rfl⟩,h.lo,rfl,rfl⟩

theorem enterRun (h : Counted q dst x s.regs) :
    Early.run (morePCAt q) s (moreAt q) imageBank = some ((loopPCAt q),entered x s) := by
  have low : s.regs.get 11 + s.regs.get 5 = frame x 1 := by
    rw [h.lo,h.page]
    rfl
  have ahead : 8192 + s.regs.get 11 = frame x 2 := by
    rw [h.lo,BitVec.add_comm]
    rfl
  apply Instruction.link (moreDecoded q)
  unfold moreOps
  erw [Segment.add (frame x 1) low,core 29 8192,Segment.add (frame x 2) (by exact ahead),
    literal (-1)]
  cases q <;> rfl

theorem enterPost (h : Counted q dst x s.regs) : Live q dst x 1 (entered x s).regs :=
  ⟨⟨⟨h.sp,h.result,h.bound,h.start,h.metaBase,h.table,h.one⟩,h.base,h.page⟩,rfl,h.count,rfl,rfl⟩

end M0.Runtime.Metadata.Construct
