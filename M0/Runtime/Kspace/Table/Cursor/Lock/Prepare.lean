import M0.Runtime.Kspace.Table.Cursor.Lock.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Steps

/-! The constructor computes a mask from the locked table's level.
The caller supplies the computed subtree origin. The interval itself
may start at any address within that subtree. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (Read)

variable {b : BootConfig} {s t u v : State} {a root limit first : PAddr}
    {d : Nat} {x y : BitVec 32} {m n : Memory}

open PadIntegral (core move literal)

def countAt (rank : PAddr) := rank + 1
def timesNineAt (rank : PAddr) := countAt rank + (countAt rank <<< 3)
def amountAt (rank : PAddr) := (timesNineAt rank + 55) &&& 63
def alignedMaskAt (rank : PAddr) :=
  (-4096 : PAddr) <<< Sail.BitVec.extractLsb (amountAt rank) 5 0

abbrev count (limit : PAddr) := countAt (Cursor.level limit)
abbrev timesNine (limit : PAddr) := timesNineAt (Cursor.level limit)
abbrev amount (limit : PAddr) := amountAt (Cursor.level limit)
abbrev alignedMask (limit : PAddr) := alignedMaskAt (Cursor.level limit)

theorem legalShift (limit : PAddr) :
    bcond .BGEU (amount limit) 52 = false ∧ alignedMask limit &&& direct 0 = subtreeBase limit := by
  unfold alignedMask amount alignedMaskAt amountAt timesNineAt countAt Cursor.level subtreeBase
  split <;> decide +kernel

def testedAt (s : State) (rank : PAddr) :=
  let t := ((s.set 10 (countAt rank)).set 11 (countAt rank <<< 3)).set 10 (timesNineAt rank)
  let t := (t.set 10 (timesNineAt rank + 55)).set 10 (amountAt rank)
  (t.set 11 52).set 11 (-4096)

def shiftedAt (s : State) (rank : PAddr) := (testedAt s rank).set 10 (alignedMaskAt rank)

variable {source lo hi baseVA : PAddr}

def resultAt (s : State) (rank : PAddr) (d : Nat) (source lo hi baseVA : PAddr) :=
  let t := (shiftedAt s rank).set 13 baseVA
  let t := ((t.set 12 (New.sp d + 128)).set 10 (Stack.addr d + 327)).set 11 source
  let t := ((t.set 14 lo).set 9 hi).set 15 hi
  (t.set 1 (PcRel.upper dfsPC KA.cursorDfs)).set 1 returnPC

abbrev result (s : State) (limit : PAddr) := resultAt s (Cursor.level limit)

variable {rank : PAddr}

theorem testRun (level : s.regs.get 8 = rank)
    (legal : bcond .BGEU (amountAt rank) 52 = false) :
    Early.run testPC s test imageBank = some (shiftPC,testedAt s rank) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [Steps.addi (countAt rank) (by exact congrArg (· + 1) level),
    Segment.shl (countAt rank <<< 3),Segment.add (timesNineAt rank),
    Steps.addi (timesNineAt rank + 55),Pool.Transfer.Caller.andi (amountAt rank) (by rfl),literal 52,
    PadIntegral.branch (dest := rv_pc% KA.cursorNew [306]) false (by decide +kernel)
      (by exact legal) (by kernel_rfl),core 11 (-4096)]
  rfl

theorem setupRun (stack : s.regs.get 2 = New.sp d) (start : s.regs.get 19 = lo)
    (locals : New.FrameArgs s.mem d source hi) (aligned : alignedMaskAt rank &&& lo = baseVA) :
    Early.run setupPC (shiftedAt s rank) setup imageBank = some (exitPC,resultAt s rank d source lo hi baseVA) := by
  have keep : alignedMaskAt rank &&& s.regs.get 19 = baseVA := by
    rw [start]
    exact aligned
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [Segment.mask baseVA (by exact keep),Steps.addi (New.sp d + 128)
      (by exact congrArg (· + 128) stack),
    PadIntegral.load (op := .ld) (x := Stack.addr d + 327) locals.token
      (by exact congrArg (· + 48) stack),
    PadIntegral.load (op := .ld) (x := source) locals.location
      (by exact congrArg (· + 56) stack),
    move lo (by exact start),PadIntegral.load (op := .ld) (x := hi) locals.ending
      (by exact congrArg (· + 16) stack),move hi,core 1 (PcRel.upper dfsPC KA.cursorDfs)]
  kernel_rfl

theorem argsPathAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (level : s.regs.get 8 = rank)
    (legal : bcond .BGEU (amountAt rank) 52 = false)
    (stack : s.regs.get 2 = New.sp d) (start : s.regs.get 19 = lo)
    (locals : New.FrameArgs s.mem d source hi) (aligned : alignedMaskAt rank &&& lo = baseVA) :
    Binary.path phys K cpu cfg testPC (s.own cpu) argsRows exitPC ((resultAt s rank d source lo hi baseVA).own cpu) := by
  have test := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (testRun level legal)
  have mask := Buddy.shiftAt cpu hc access shiftPC 10 11 10 shift (s := testedAt s rank)
    (v := alignedMaskAt rank) rfl
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (setupRun stack start locals aligned)
  exact (test.append mask).append setup

end M0.Runtime.Kspace.Table.Cursor.Lock
