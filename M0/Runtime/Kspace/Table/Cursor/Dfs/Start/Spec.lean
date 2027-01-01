import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Span
import M0.Runtime.Kspace.Table.Cursor.New.Layout
import M0.Runtime.Kspace.Table.AllocEntry.Read
import M0.Runtime.FrameAllocator.Buddy.Shift
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Borrow.Segment.Steps
import M0.Runtime.Metadata.Steps

/-! Stack-relative input for a nonleaf DFS call. The caller can keep
the saved descriptor anywhere above the current stack pointer. Both
the initial and the recursive calls pass the range in registers. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open PadIntegral (Read)

def bytes : BitVec 12 := 128
def sp (d : Nat) := Stack.addr (d-128)
def ppnMask : PAddr := (BitVec.ofInt 64 (-1048576)) >>> 14

structure Room (d : Nat) : Prop where
  aligned : d % 8 = 0
  lower : 128 ≤ d
  upper : d ≤ initStackSize

/-- Shared by the leaf early return and the nonleaf interval scan. -/
structure InputFrame (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (l : BitVec 8) : Prop where
  room : Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  ptr : Read imageBank s.mem (s.regs.get 12) 8 (Slot.va a 0)
  above : initStackPA.toNat + d ≤ (physical (s.regs.get 12)).toNat
  frame : Slot.Frame b a
  level : Word s.mem (Slot.pa b a 0 + 3) 1 l

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice) :
    Prop extends input : InputFrame b s a d r.depth.level where
  base : s.regs.get 13 = r.base
  low : s.regs.get 14 = r.low
  high : s.regs.get 15 = r.high
  valid : r.Valid

structure Post (b : BootConfig) (s t : State) (a : PAddr) (d : Nat) (r : Slice) : Prop where
  stack : t.regs.get 2 = sp d
  gp : t.regs.get 3 = s.regs.get 3
  tp : t.regs.get 4 = s.regs.get 4
  saved : Callee.Frame.Saved bytes (sp d) s.regs t.mem
  ptr : t.regs.get 23 = direct a + BitVec.ofNat 64 (8 * r.first)
  left : t.regs.get 25 = BitVec.ofNat 64 (512 - r.first)
  count : t.regs.get 26 = BitVec.ofNat 64 (r.stop - r.first)
  stride : t.regs.get 22 = r.depth.word
  current : t.regs.get 20 = BitVec.ofNat 64 r.first * r.depth.word + r.base
  following : t.regs.get 24 = r.depth.word * (BitVec.ofNat 64 r.first + 1) + r.base
  node : t.regs.get 21 = Slot.va a 0
  bias : t.regs.get 27 = Setup.metaBase
  mask : Read imageBank t.mem (sp d + 8) 8 ppnMask
  high : t.regs.get 8 = r.high
  low : t.regs.get 9 = r.low
  location : t.regs.get 18 = s.regs.get 11
  token : t.regs.get 19 = s.regs.get 10
  level : Word t.mem (Slot.pa b a 0 + 3) 1 r.depth.level
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (physical (sp d)) 128

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a d r⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
