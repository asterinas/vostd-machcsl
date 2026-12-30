import M0.Runtime.Kspace.Table.Cursor.Inspect
import M0.Runtime.Metadata.Scan.Route

/-! The two level branches converge before building the call arguments.
The shorter path skips the 1 GiB comparison. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (core move literal branch)
variable {s t u : State} {root limit : PAddr} {d : Nat} {x : BitVec 32}

def alternatives := test ++ (small ++ third) ++ large

def configured (s : State) (limit : PAddr) :=
  let s := if wide limit then s else s.set 11 (limit >>> 30)
  s.set 15 (level limit)

theorem select (range : Range limit) (source : s.regs.get 10 = limit)
    (check : s.regs.get 12 = limit >>> 39) :
    Route alternatives testPC s setupPC (configured s limit) := by
  have testRun : Early.run testPC s test imageBank =
      some (if wide limit then largePC else smallPC,s) := by
    apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
    erw [branch (dest := largePC) (wide limit) (by decide +kernel)
      (by change bcond .BNE (s.regs.get 12) 0 = _; rw [check]; exact Range.wideTest _)
      (by kernel_rfl)]
    split <;> rfl
  unfold alternatives configured level
  cases flag : wide limit with
  | true =>
    rw [flag] at testRun
    have yes : Early.run largePC s large imageBank = some (setupPC,s.set 15 4) := by
      apply Instruction.link (ops := rv_ops% large) (by kernel_rfl)
      erw [literal 4,Steps.jump setupPC]
      rfl
    exact ((Route.exactRun testRun).left _).append (.exactRun yes)
  | false =>
    rw [flag] at testRun
    have no : Early.run smallPC s small imageBank =
        some (thirdPC,s.set 11 (limit >>> 30)) := by
      apply Instruction.link (ops := rv_ops% small) (by kernel_rfl)
      erw [Segment.shr (limit >>> 30) (by change s.regs.get 10 >>> 30 = _; rw [source]),
        branch (dest := thirdPC) true (by decide +kernel) (by exact range.thirdTest)
          (by kernel_rfl)]
      rfl
    have put : Early.run thirdPC (s.set 11 (limit >>> 30)) third imageBank =
        some (setupPC,(s.set 11 (limit >>> 30)).set 15 3) := by
      apply Instruction.link (ops := rv_ops% third) (by kernel_rfl)
      erw [literal 3]
      rfl
    exact ((Route.exactRun testRun).append ((Route.exactRun no).append (.exactRun put))).left _

def withArgs (t : State) (d : Nat) :=
  let sp := Stack.addr d
  let r := (t.regs.set 12 (PcRel.upper setupPC location)).set 10 (sp + 208)
  let r := ((r.set 11 sp).set 13 location).set 12 (sp + 327)
  let r := (r.set 14 (sp + 32)).set 1 (PcRel.upper callPC exitPC)
  State.mk (r.set 1 returnPC) t.mem

theorem argsRun (stack : t.regs.get 2 = Stack.addr d) :
    Early.run setupPC t setup imageBank = some (exitPC,withArgs t d) := by
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [core 12 (PcRel.upper setupPC location),
    Steps.addi (Stack.addr d + 208) (by exact congrArg (· + 208) stack),
    move (Stack.addr d) (by exact stack),core 13 location,
    Steps.addi (Stack.addr d + 327) (by exact congrArg (· + 327) stack),
    Steps.addi (Stack.addr d + 32) (by exact congrArg (· + 32) stack),
    core 1 (PcRel.upper callPC exitPC)]
  kernel_rfl

end M0.Runtime.Kspace.Table.Cursor
