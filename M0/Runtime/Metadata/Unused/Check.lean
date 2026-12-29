import M0.Runtime.Metadata.Unused.Push
import M0.Runtime.Metadata.Steps

/-! The constructor checks both arguments together with a shift by 52,
checks the tracked upper bound, and tests the first frame for page
alignment a second time before inspecting its descriptor. -/
namespace M0.Runtime.Metadata.Unused
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (Read core branch load)
open Scan (Interval)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

def alignOps (q : SegmentKind) : List Instruction :=
  let p := q.base+28
  [⟨p,p+4,.core (.or 13 12 11)⟩,
   ⟨p+4,p+6,.core (.simple (.slli 13 13 0x34))⟩,
   ⟨p+6,p+8,.core (.simple (.branch .BEQ 13 0 0x6))⟩]

theorem alignDecoded (q : SegmentKind) : (alignAt q).map Site.instruction = alignOps q := by
  cases q <;> kernel_rfl

def validateOps (q : SegmentKind) : List Instruction :=
  let p := (alignPCAt q)
  [⟨p,p+4,.core (.simple (.auipc 14 (PcRel.hi20 p KA.maxPaddr)))⟩,
   ⟨p+4,p+8,.load .ld 13 14 q.limitImm⟩,
   ⟨p+8,p+12,.core (.simple (.branch .BGEU 13 12 0x2e))⟩]

theorem validateDecoded (q : SegmentKind) : (validateAt q).map Site.instruction = validateOps q := by
  cases q <;> kernel_rfl

def rangeOps (q : SegmentKind) : List Instruction :=
  let p := (checkedPCAt q)
  [⟨p,p+4,.core (.simple (.branch .BGEU 11 12 0x1b4))⟩,
   ⟨p+4,p+6,.core (.simple (.lui 13 0x1))⟩,
   ⟨p+6,p+8,.core (.simple (.addi 13 13 0xfff))⟩,
   ⟨p+8,p+12,.core (.simple (.and 15 11 13))⟩,
   ⟨p+12,p+14,.core (.simple (.branch .BEQ 15 0 0x6))⟩]

theorem rangeDecoded (q : SegmentKind) : (rangeAt q).map Site.instruction = rangeOps q := by
  cases q <;> kernel_rfl

theorem pageBits {a : PAddr} (aligned : a.toNat % 4096 = 0) : a &&& 4095 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 12).trans aligned

private theorem shift {a : PAddr} (aligned : a.toNat % 4096 = 0) : a <<< 52 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change (a.toNat * 2^52) % 2^64 = 0
  omega

theorem aligned {b : BootConfig} {x : Interval} (h : Scan.Bounds b x) :
    (x.hi ||| x.lo) <<< 52 = 0 := by
  rw [BitVec.shiftLeft_or_distrib,shift h.hiAligned,shift h.loAligned]
  rfl

def checked (q : SegmentKind) (b : BootConfig) (s : State) : State :=
  ⟨(s.regs.set 14 (limitBase q)).set 13 b.limit,s.mem⟩

def ranged (s : State) : State :=
  ⟨(s.regs.set 13 4095).set 15 0,s.mem⟩

variable {b : BootConfig} {x : Interval} {s : State} {mem : Memory}

theorem lowerRead (q : SegmentKind) (h : Track.Published (Track.region b) mem) :
    Read imageBank mem ((startBase q)+(q.startImm.signExtend 64)) 8 (FrameMeta.trackedStart b) :=
  by cases q <;> exact ⟨by decide +kernel,h.beginAt⟩

theorem upperRead (q : SegmentKind) (h : Track.Published (Track.region b) mem) :
    Read imageBank mem ((limitBase q)+(q.limitImm.signExtend 64)) 8 b.limit :=
  by cases q <;> exact ⟨by decide +kernel,h.endAt⟩

theorem alignRun (q : SegmentKind) (bounds : Scan.Bounds b x) (lo : s.regs.get 11 = x.lo)
    (hi : s.regs.get 12 = x.hi) :
    Early.run (q.base+28) s (alignAt q) imageBank = some ((alignPCAt q),s.set 13 0) := by
  apply Instruction.link (alignDecoded q)
  unfold alignOps
  erw [core 13 (x.hi ||| x.lo)
      (by simp only [Action.compute,checkedWrite,applyWord_eq,lo,hi]; rfl),
    Segment.shl 0 (by exact aligned bounds),
    branch (dest := (alignPCAt q)) true (by cases q <;> decide +kernel) (by rfl) (by cases q <;> kernel_rfl)]
  rw [RegMap.set_set_same]
  cases q <;> rfl

theorem validateRun (q : SegmentKind) (hi : s.regs.get 12 ≤ b.limit)
    (pub : Track.Published (Track.region b) s.mem) :
    Early.run (alignPCAt q) s (validateAt q) imageBank = some ((checkedPCAt q),checked q b s) := by
  have cond : bcond .BGEU b.limit (s.regs.get 12) = true := by
    simp [bcond,BitVec.ult_eq_decide]
    exact hi
  apply Instruction.link (validateDecoded q)
  unfold validateOps
  erw [core 14 (limitBase q),load (op := .ld) (x := b.limit) (upperRead q pub),
    branch (dest := (checkedPCAt q)) true (by cases q <;> decide +kernel) (by exact cond) (by cases q <;> kernel_rfl)]
  rfl

theorem rangeRun (q : SegmentKind) (positive : s.regs.get 11 < s.regs.get 12)
    (page : (s.regs.get 11).toNat % 4096 = 0) :
    Early.run (checkedPCAt q) s (rangeAt q) imageBank = some ((preparePCAt q),ranged s) := by
  have cond : bcond .BGEU (s.regs.get 11) (s.regs.get 12) = false := by
    simp [bcond,BitVec.ult_eq_decide]
    exact positive
  apply Instruction.link (rangeDecoded q)
  unfold rangeOps
  erw [branch (dest := (checkedPCAt q)+0x1b4) false (by cases q <;> decide +kernel) cond (by cases q <;> kernel_rfl),
    core 13 4096,core 13 4095,Segment.mask 0 (by exact pageBits page),
    branch (dest := (preparePCAt q)) true (by cases q <;> decide +kernel) (by rfl) (by cases q <;> kernel_rfl)]
  rw [RegMap.set_set_same]
  cases q <;> rfl

end M0.Runtime.Metadata.Unused
