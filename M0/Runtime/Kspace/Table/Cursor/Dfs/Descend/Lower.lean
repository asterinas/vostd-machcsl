import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Spec
import M0.Runtime.Kspace.Table.Lock.Link
import M0.Runtime.Metadata.Scan.Route

/-! The callback leaves a0 pointing at the acquired descriptor.
After storing this pointer, a4 is the greater of the lower bounds. -/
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

def called (s : State) := (s.set 1 (PcRel.upper entry KA.rootLock)).set 1 resumePC

theorem callRun (s : State) :
    Early.run entry s call imageBank = some (KA.rootLock,called s) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [core 1 (PcRel.upper entry KA.rootLock)]
  kernel_rfl

abbrev Acquired (b : BootConfig) (s t : State) (a : PAddr) (x : BitVec 32) :=
  Table.Lock.Post (called s) t (Slot.pa b a 0 + 4) x

def lower (t : State) (a : PAddr) (d : Nat) (r : Slice) (i : Nat) (l : Depth) : State :=
  ⟨t.regs.set 14 (child r i l).low,put (physical (Start.sp d + 16)) 8 (Slot.va a 0) t.mem⟩

theorem lowerRoute (h : Ready b s a d r i l x) (out : Acquired b s t a x) :
    Route (low ++ setLow) resumePC t highPC (lower t a d r i l) := by
  have sp : t.regs.get 2 = Start.sp d := (out.keeps 2 (by decide)).trans h.stack
  have old : t.regs.get 9 = r.low := (out.keeps 9 (by decide)).trans h.low
  have here : t.regs.get 20 = Step.lower r i := (out.keeps 20 (by decide)).trans h.current
  have ptr : t.regs.get 10 = Slot.va a 0 := out.frame.trans h.ptr
  have slot := (h.room.slot 16).1
  have branchEq : bcond .BLTU (t.regs.get 20) (t.regs.get 9) = (Step.lower r i).ult r.low := by
    rw [old,here]; rfl
  cases c : (Step.lower r i).ult r.low
  · apply Route.exactRun
    apply Instruction.link (ops := rv_ops% (low ++ setLow)) (by kernel_rfl)
    erw [move r.low old,Segment.store (op := .sd) (va := Start.sp d + 16) slot.1
      (out.writes.has (h.space slot.2)) (Slot.va a 0)
      (by exact congrArg (· + 16) sp) (by exact ptr),
      branch (dest := highPC) false (by decide +kernel) (by exact branchEq.trans c) (by kernel_rfl),
      move (Step.lower r i) (by exact here),RegMap.set_set_same]
    simp only [lower,child,c,Bool.false_eq_true,ite_false]
    rfl
  · apply Route.left
    apply Route.exactRun
    apply Instruction.link (ops := rv_ops% low) (by kernel_rfl)
    erw [move r.low old,Segment.store (op := .sd) (va := Start.sp d + 16) slot.1
      (out.writes.has (h.space slot.2)) (Slot.va a 0)
      (by exact congrArg (· + 16) sp) (by exact ptr),
      branch (dest := highPC) true (by decide +kernel) (by exact branchEq.trans c) (by kernel_rfl)]
    simp only [lower,child,c,ite_true]
    rfl

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
