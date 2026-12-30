import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Lower

/-! The final comparison takes the smaller exclusive upper bound.
Both outcomes call the same function at the following lower depth. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open Start (Depth Slice)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t u v : State} {a z : PAddr}
    {d i : Nat} {x : BitVec 32} {r : Slice} {l : Depth}

open PadIntegral (core move branch)

def upper (t : State) (r : Slice) (i : Nat) (l : Depth) :=
  t.set 15 (child r i l).high

theorem upperRoute (stop : t.regs.get 8 = r.high)
    (following : t.regs.get 24 = Step.lower r (i+1)) (l : Depth) :
    Route (high ++ setHigh) highPC t recursePC (upper t r i l) := by
  have branchEq : bcond .BLTU (t.regs.get 8) (t.regs.get 24) =
      r.high.ult (Step.lower r (i+1)) := by rw [stop,following]; rfl
  cases c : r.high.ult (Step.lower r (i+1))
  · apply Route.exactRun
    apply Instruction.link (ops := rv_ops% (high ++ setHigh)) (by kernel_rfl)
    erw [move r.high stop,
      branch (dest := recursePC) false (by decide +kernel) (by exact branchEq.trans c) (by kernel_rfl),
      move (Step.lower r (i+1)) (by exact following),RegMap.set_set_same,Steps.jump recursePC]
    simp only [upper,child,c,Bool.false_eq_true,ite_false]
    rfl
  · apply Route.left
    apply Route.exactRun
    apply Instruction.link (ops := rv_ops% high) (by kernel_rfl)
    erw [move r.high stop,
      branch (dest := recursePC) true (by decide +kernel) (by exact branchEq.trans c) (by kernel_rfl)]
    simp only [upper,child,c,ite_true]
    rfl

def send (s : State) (d : Nat) (r : Slice) (i : Nat) :=
  let t := (s.set 12 (Start.sp d + 16)).set 10 (s.regs.get 19)
  let t := (t.set 11 (s.regs.get 18)).set 13 (Step.lower r i)
  (t.set 1 (PcRel.upper jumpPC KA.cursorDfs)).set 1 returnPC

theorem enterRun (stack : s.regs.get 2 = Start.sp d)
    (here : s.regs.get 20 = Step.lower r i) :
    Early.run recursePC s enter imageBank = some (exitPC,send s d r i) := by
  apply Instruction.link (ops := rv_ops% enter) (by kernel_rfl)
  erw [Steps.addi (Start.sp d + 16) (by exact congrArg (· + 16) stack),
    move (s.regs.get 19),move (s.regs.get 18),move (Step.lower r i) (by exact here),
    core 1 (PcRel.upper jumpPC KA.cursorDfs)]
  kernel_rfl

def result (t : State) (a : PAddr) (d : Nat) (r : Slice) (i : Nat) (l : Depth) :=
  send (upper (lower t a d r i l) r i l) d r i

theorem route (h : Ready b s a d r i l x) (out : Acquired b s t a x) :
    Route sites resumePC t exitPC (result t a d r i l) := by
  have stop : t.regs.get 8 = r.high := (out.keeps 8 (by decide)).trans h.high
  have following : t.regs.get 24 = Step.lower r (i+1) := (out.keeps 24 (by decide)).trans h.following
  have ptr : t.regs.get 2 = Start.sp d := (out.keeps 2 (by decide)).trans h.stack
  have here : t.regs.get 20 = Step.lower r i := (out.keeps 20 (by decide)).trans h.current
  have upperPath := upperRoute (t := lower t a d r i l) stop following l
  have enterPath := enterRun (s := upper (lower t a d r i l) r i l) ptr here
  exact ((lowerRoute h out).append upperPath).append (.exactRun enterPath)

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
