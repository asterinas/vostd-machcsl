import M0.Runtime.Kspace.Table.DirectMap.Spec
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Unused.Check
import Batteries.Tactic.OpenPrivate

/-! Reassemble the cursor and check the alignment and order of
the interval before entering the page-size selection loop. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr} {l : Depth}

open PadIntegral (branch core literal)
open private M0.Runtime.Metadata.Unused.shift from M0.Runtime.Metadata.Unused.Check

def readBack (s : State) (w x y : PAddr) :=
  ((((s.set 10 w).set 11 x).set 12 y).set 13 0).set 13 0

def staged (s : State) (d : Nat) (v w x y : PAddr) : State :=
  ⟨(readBack s w x y).regs,put (physical (Stack.addr d + 208)) 8 0
    (install s.mem (header d v w x y))⟩

def checked (s : State) := (s.set 20 (-1)).set 20 (direct 0)
def started (s : State) :=
  let t := ((checked s).set 10 0).set 21 4096
  ((t.set 22 0x304).set 23 2).set 24 1

theorem reloadRun (h : Ready s d limit v w x y) :
    Early.run entry s reload imageBank = some (savePC,readBack s w x y) := by
  have aligned : s.regs.get 19 <<< 52 = 0 := by rw [h.size]; exact M0.Runtime.Metadata.Unused.shift h.range.aligned
  apply Instruction.link (ops := rv_ops% reload) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) h.first (by exact congrArg (· + 160) h.stack),
    PadIntegral.load (op := .ld) h.second (by exact congrArg (· + 168) h.stack),
    PadIntegral.load (op := .ld) h.third (by exact congrArg (· + 176) h.stack),
    Segment.shl 0 (by exact aligned),Segment.shr 0 (by
      exact (show (0 : PAddr) >>> 52 = 0 by decide +kernel))]
  rfl

theorem area (room : Cursor.Room d) : Slots.Area d 48 32 headerSlots := by
  have := room.upper
  exact Slots.area _ _ _ _ room.aligned (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem Ready.store (h : Ready s d limit v w x y) : CanStore s.mem (header d v w x y) :=
  StackStores.ready _ h.space (area h.room).ready

theorem saveRun (h : Ready s d limit v w x y) :
    Early.run savePC (readBack s w x y) save imageBank = some (checkPC,staged s d v w x y) := by
  have extra := (h.room.slot 208).1
  have stores : CanStore s.mem ((Stack.addr d + 48,v)::(Stack.addr d + 56,w)::
      (Stack.addr d + 64,x)::(Stack.addr d + 72,y)::[(Stack.addr d + 208,0)]) := by
    change CanStore s.mem (header d v w x y ++ [(Stack.addr d + 208,0)])
    intro q hit
    rw [List.map_append,List.mem_append] at hit
    rcases hit with old|last
    · exact h.store q old
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at last
    subst q
    exact ⟨extra.1,h.space extra.2⟩
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [Segment.save stores (by exact congrArg (· + 48) h.stack) (by exact h.tag),
    Segment.save stores.tail (by exact congrArg (· + 56) h.stack),
    Segment.save stores.tail.tail (by exact congrArg (· + 64) h.stack),
    Segment.save stores.tail.tail.tail (by exact congrArg (· + 72) h.stack),
    Segment.save stores.tail.tail.tail.tail (by exact congrArg (· + 208) h.stack)]
  rfl

theorem checkRun (h : s.regs.get 13 = 0) :
    Early.run checkPC s check imageBank = some (beginPC,s) := by
  have ok : bcond .BNE (s.regs.get 13) 0 = false := by rw [h]; rfl
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [branch (dest := unalignedPC) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
  rfl

theorem beginRun (range : Cursor.Range limit) (high : s.regs.get 21 = direct limit) :
    Early.run beginPC s beginRange imageBank = some (initPC,checked s) := by
  have ok : bcond .BGEU (direct 0) (s.regs.get 21) = false := by
    simp only [bcond,high,range.forward,Bool.not_true]
  apply Instruction.link (ops := rv_ops% beginRange) (by kernel_rfl)
  erw [literal (-1),Segment.shl (direct 0) (by exact (show (-1 : PAddr) <<< 47 = direct 0 by decide +kernel)),
    branch (dest := emptyPC) false
    (by decide +kernel) (by exact ok) (by kernel_rfl)]
  rfl

theorem initRun (s : State) :
    Early.run initPC (checked s) init imageBank = some (choosePC,started s) := by
  apply Instruction.link (ops := rv_ops% init) (by kernel_rfl)
  erw [literal 0,core 21 4096,literal 0x304,literal 2,literal 1,Steps.jump choosePC]
  rfl

theorem prepareRun (h : Ready s d limit v w x y) :
    Early.run entry s prepare imageBank = some (choosePC,started (staged s d v w x y)) :=
  Early.run_chain (Early.run_chain (Early.run_chain (reloadRun h) (saveRun h))
    (checkRun (s := staged s d v w x y) rfl))
    (Early.run_chain (beginRun (s := staged s d v w x y) h.range h.high) (initRun _))

end M0.Runtime.Kspace.Table.DirectMap
