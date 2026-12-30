import M0.Runtime.Kspace.Table.DirectMap.Replace.Return.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Steps

/-! Follow the exact tag-four branch. Only the discriminant slot
is written, independently of the contents of the unused payload. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Prologue (slots)

open PadIntegral (literal branch)

theorem Ready.frame (h : Ready s r d) : Cursor.Room (depth d) := by
  obtain ⟨a,b⟩ := h.room
  have := h.lower
  unfold depth
  constructor <;> omega

theorem Ready.parent (h : Ready s r d) : Cursor.Room (d-160) := by
  obtain ⟨a,b⟩ := h.room
  have := h.lower
  constructor <;> omega

def tested (s : State) := ((s.set 11 4).set 10 1).set 10 2
def chosen (s : State) := (s.set 10 2).set 11 1
def destination (d : Nat) := physical (Enter.sp d + 24)
def written (s : State) (d : Nat) : State :=
  ⟨s.regs.set 10 2,put (destination d) 8 2 s.mem⟩
def saved (s : State) (d : Nat) := written (chosen (tested s)) d

theorem testRun (h : Ready s r d) :
    Early.run entry s test imageBank = some (mergePC,tested s) := by
  have tag : Read imageBank s.mem (Stack.addr (depth d) + 8) 1 4 :=
    ⟨(Invoke.single h.frame h.space 8).ok,h.tag⟩
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) tag (by exact congrArg (· + 8) h.stack),
    literal 1,branch (dest := mergePC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
    Steps.addi 2 (by kernel_rfl)]
  rfl

theorem chooseRun (s : State) :
    Early.run mergePC (tested s) choose imageBank = some (emptyPC,chosen (tested s)) := by
  apply Instruction.link (ops := rv_ops% choose) (by kernel_rfl)
  erw [Pool.Transfer.Caller.andi 2 (by kernel_rfl),
    branch (dest := treePC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
    literal 1,branch (dest := emptyPC) true (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem emptyRun (h : Ready s r d) :
    Early.run emptyPC (chosen (tested s)) empty imageBank = some (restorePC,saved s d) := by
  have slot := h.parent.slot 24
  have out : s.regs.get 8 + 0#64 = Enter.sp d + 24 := by rw [BitVec.add_zero,h.receiver]
  apply Instruction.link (ops := rv_ops% empty) (by kernel_rfl)
  erw [literal 2,Segment.store (op := .sd) (va := Enter.sp d + 24) slot.1.1
    (h.space slot.1.2) 2 (by exact out) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.Replace.Return
