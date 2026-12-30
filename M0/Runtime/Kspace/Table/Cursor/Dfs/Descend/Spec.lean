import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Code
import M0.Runtime.Kspace.Table.Cursor.Dfs.Step.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Decode.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Push
import M0.Runtime.Kspace.Table.Cursor.Node

/-! A recursive DFS acquires the selected child's lock, spills its
descriptor and passes the intersection of the caller's half-open
range and the current PTE span. The depth and index stay symbolic. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open Start (Depth Slice)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

def child (r : Slice) (i : Nat) (l : Depth) : Slice where
  depth := l
  base := Step.lower r i
  low := if (Step.lower r i).ult r.low then r.low else Step.lower r i
  high := if r.high.ult (Step.lower r (i+1)) then r.high else Step.lower r (i+1)

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat)
    (r : Slice) (i : Nat) (l : Depth) (x : BitVec 32) : Prop where
  room : Start.Room d
  stack : s.regs.get 2 = Start.sp d
  space : Walk.StackSpace s.mem
  ptr : s.regs.get 10 = Slot.va a 0
  frame : Slot.Frame b a
  level : Word s.mem (Slot.pa b a 0 + 3) 1 l.level
  lock : Word s.mem (Slot.pa b a 0 + 4) 4 x
  clear : x &&& 255 = 0
  low : s.regs.get 9 = r.low
  high : s.regs.get 8 = r.high
  current : s.regs.get 20 = Step.lower r i
  following : s.regs.get 24 = Step.lower r (i+1)

structure Post (b : BootConfig) (s t : State) (a : PAddr) (d : Nat)
    (r : Slice) (i : Nat) (l : Depth) (x : BitVec 32) : Prop where
  stack : t.regs.get 2 = Start.sp d
  space : Walk.StackSpace t.mem
  desc : t.regs.get 12 = Start.sp d + 16
  ptr : PadIntegral.Read imageBank t.mem (Start.sp d + 16) 8 (Slot.va a 0)
  level : Word t.mem (Slot.pa b a 0 + 3) 1 l.level
  lock : Word t.mem (Slot.pa b a 0 + 4) 4 (x ^^^ 1)
  base : t.regs.get 13 = (child r i l).base
  low : t.regs.get 14 = (child r i l).low
  high : t.regs.get 15 = (child r i l).high
  token : t.regs.get 10 = s.regs.get 19
  location : t.regs.get 11 = s.regs.get 18
  ra : t.regs.get 1 = returnPC
  keeps : ∀ k : BitVec 5, k ∉ [1,5,10,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  edits : ∃ m, Writes s.mem m (Slot.pa b a 0 + 4) 4 ∧
    Writes m t.mem (physical (Start.sp d + 16)) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat)
    (r : Slice) (i : Nat) (l : Depth) (x : BitVec 32) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a d r i l x⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
