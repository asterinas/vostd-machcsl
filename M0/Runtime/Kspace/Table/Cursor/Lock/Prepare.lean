import M0.Runtime.Kspace.Table.Cursor.Lock.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Steps

/-! The constructor computes a mask from the locked table's level.
For both possible levels the direct-map start is already aligned to
the full subtree span, and the dynamic shift passes the bounds test. -/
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

def count (limit : PAddr) := Cursor.level limit + 1
def timesNine (limit : PAddr) := count limit + (count limit <<< 3)
def amount (limit : PAddr) := (timesNine limit + 55) &&& 63
def alignedMask (limit : PAddr) :=
  (-4096 : PAddr) <<< Sail.BitVec.extractLsb (amount limit) 5 0

theorem legalShift (limit : PAddr) :
    bcond .BGEU (amount limit) 52 = false ∧ alignedMask limit &&& direct 0 = subtreeBase limit := by
  unfold alignedMask amount timesNine count Cursor.level subtreeBase
  split <;> decide +kernel

def tested (s : State) (limit : PAddr) :=
  let t := ((s.set 10 (count limit)).set 11 (count limit <<< 3)).set 10 (timesNine limit)
  let t := (t.set 10 (timesNine limit + 55)).set 10 (amount limit)
  (t.set 11 52).set 11 (-4096)

def shifted (s : State) (limit : PAddr) := (tested s limit).set 10 (alignedMask limit)

def result (s : State) (limit : PAddr) (d : Nat) :=
  let t := (shifted s limit).set 13 (subtreeBase limit)
  let t := ((t.set 12 (New.sp d + 128)).set 10 (Stack.addr d + 327)).set 11 Cursor.location
  let t := ((t.set 14 (direct 0)).set 9 (direct limit)).set 15 (direct limit)
  (t.set 1 (PcRel.upper dfsPC KA.cursorDfs)).set 1 returnPC

theorem testRun (level : s.regs.get 8 = Cursor.level limit) :
    Early.run testPC s test imageBank = some (shiftPC,tested s limit) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [Steps.addi (count limit) (by exact congrArg (· + 1) level),
    Segment.shl (count limit <<< 3),Segment.add (timesNine limit),
    Steps.addi (timesNine limit + 55),Pool.Transfer.Caller.andi (amount limit) (by rfl),literal 52,
    PadIntegral.branch (dest := rv_pc% KA.cursorNew [306]) false (by decide +kernel)
      (by exact (legalShift limit).1) (by kernel_rfl),core 11 (-4096)]
  rfl

theorem setupRun (stack : s.regs.get 2 = New.sp d) (start : s.regs.get 19 = direct 0)
    (locals : New.Locals s.mem limit d) :
    Early.run setupPC (shifted s limit) setup imageBank = some (exitPC,result s limit d) := by
  have keep : alignedMask limit &&& s.regs.get 19 = subtreeBase limit := by
    rw [start]
    exact (legalShift limit).2
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [Segment.mask (subtreeBase limit) (by exact keep),Steps.addi (New.sp d + 128)
      (by exact congrArg (· + 128) stack),
    PadIntegral.load (op := .ld) (x := Stack.addr d + 327) locals.token
      (by exact congrArg (· + 48) stack),
    PadIntegral.load (op := .ld) (x := Cursor.location) locals.location
      (by exact congrArg (· + 56) stack),
    move (direct 0) (by exact start),PadIntegral.load (op := .ld) (x := direct limit) locals.ending
      (by exact congrArg (· + 16) stack),move (direct limit),core 1 (PcRel.upper dfsPC KA.cursorDfs)]
  kernel_rfl

theorem argsPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (level : s.regs.get 8 = Cursor.level limit)
    (stack : s.regs.get 2 = New.sp d) (start : s.regs.get 19 = direct 0)
    (locals : New.Locals s.mem limit d) :
    Binary.path phys K cpu cfg testPC (s.own cpu) argsRows exitPC ((result s limit d).own cpu) := by
  have test := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (testRun level)
  have mask := Buddy.shiftAt cpu hc access shiftPC 10 11 10 shift (s := tested s limit)
    (v := alignedMask limit) rfl
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (setupRun stack start locals)
  exact (test.append mask).append setup

end M0.Runtime.Kspace.Table.Cursor.Lock
