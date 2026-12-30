import M0.Runtime.Kspace.Table.Cursor.Dfs.Decode.Code
import M0.Runtime.Kspace.Table.AllocEntry.Read
import M0.Runtime.Metadata.Borrow.Encode.Physical

/-! A nonleaf PTE and a live inner node suffice to produce the
child descriptor. No lock or bounds on the sibling list are needed. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Report (Word)

def mask : PAddr := (BitVec.ofInt 64 (-1048576)) >>> 14

theorem bias : (-1 : PAddr) <<< 45 = Setup.metaBase := by decide +kernel

structure Ready (b : BootConfig) (s : State) (parent child : PAddr) : Prop where
  frame : Slot.Frame b parent
  inner : ∃ l : BitVec 8, Word s.mem (Slot.pa b parent 0 + 3) 1 l ∧ l ≠ 1
  node : s.regs.get 21 = Slot.va parent 0
  fits : Encode.Fits child
  pte : s.regs.get 10 = Encode.encoded child 0
  bias : s.regs.get 27 = Setup.metaBase
  maskAt : PadIntegral.Read imageBank s.mem (s.regs.get 2 + 8) 8 mask

structure Post (s t : State) (child : PAddr) : Prop where
  ptr : t.regs.get 10 = Slot.va child 0
  token : t.regs.get 11 = s.regs.get 19
  location : t.regs.get 12 = s.regs.get 18
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (child : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t child⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
