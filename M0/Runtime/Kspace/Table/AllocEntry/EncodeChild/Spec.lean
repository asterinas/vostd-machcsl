import M0.Runtime.Kspace.Table.AllocEntry.Zero.Spec
import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Stack
import M0.Runtime.Metadata.Borrow.Encode.Physical

/-! Form a non-leaf PTE with zero software flags. The level byte is
read through the child descriptor mapping. The ascending stack index
allows the encoder to borrow sixteen bytes below this frame. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)
open Claimed (dest)

def start (d : Nat) := physical (Stack.addr (d-16))
def rows := fillRows ++ Encode.rows

structure Input (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (l : BitVec 8) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  one : s.regs.get 9 = 1
  result : s.regs.get 10 = Slot.va a 0
  slot : s.regs.get 21 = Slot.va a 0
  address : ((1 : PAddr) <<< 51) + s.regs.get 22 = a
  level : Word s.mem (Slot.pa b a 0 + 3) 1 l
  frame : Slot.Frame b a
  fits : Encode.Fits a
  space : Walk.StackSpace s.mem
  room : Room d
  lower : 16 ≤ d

structure Post (s t : State) (a : PAddr) (d : Nat) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  descriptor : t.regs.get 18 = Slot.va a 0
  encoded : t.regs.get 10 = Encode.encoded a 0
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,18] → t.regs.get k = s.regs.get k
  writes : ∃ m, Writes s.mem m (physical (dest d)) 16 ∧ Writes m t.mem (start d) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) : Binary.Contract GF where
  entry := lockReturn
  exitPC := reprReturn
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a d⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
