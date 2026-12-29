import M0.Runtime.FrameAllocator.Enlist.Code
import M0.Runtime.FrameAllocator.Insert.Spec
import M0.Runtime.Metadata.Borrow.Slot.Link

namespace M0.Runtime.FrameAllocator.Enlist
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Iris
open Report (Word)

structure Owned (b : BootConfig) (m : Memory) (lo : PAddr) (k : Nat) : Prop where
  first : Word m (Slot.pa b lo 0) 8 0
  second : Word m (Slot.pa b lo 1) 8 0
  order : Word m (Slot.pa b lo 2) 8 (BitVec.ofNat 64 k)
  tag : Word m (Slot.pa b lo 7) 8 0
  ref : Word m (Slot.pa b lo 5) 8 (-2)
  vtable : Word m (Slot.pa b lo 6) 8 table

structure Ready (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) : Prop where
  frame : Slot.Frame b lo
  cell : Slot.Cell b s.mem lo
  cursor : s.regs.get 9 = Unused.cursor lo
  addr : s.regs.get 11 = Slot.va lo 5
  unused : s.regs.get 12 = -1
  order : s.regs.get 18 = BitVec.ofNat 64 k

structure Post (b : BootConfig) (s t : State) (lo : PAddr) (k : Nat) : Prop where
  pool : t.regs.get 8 = s.regs.get 27
  offset : t.regs.get 24 = 0
  keeps : ∀ i : BitVec 5, i ∉ [8,10,13,24] → t.regs.get i = s.regs.get i
  owned : Owned b t.mem lo k
  writes : Writes s.mem t.mem (Slot.pa b lo 0) 56

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t lo k⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Enlist
