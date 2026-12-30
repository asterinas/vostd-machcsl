import M0.Runtime.Kspace.Table.Guard.Code
import M0.Runtime.Kspace.Table.Clear.Spec
import M0.Runtime.Metadata.Borrow.Guard.Spec

/-! The page-table constructor increments the caller's CPU-local
preemption counter. Its previous value and the stack location are
parameters. Only the CPU-local counter changes in memory. -/
namespace M0.Runtime.Kspace.Table.Guard
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)

def location : PAddr := literalPC + 0x20d90

structure Ready (s : State) (a : PAddr) (x : BitVec 32) : Prop
    extends Borrow.Guard.Ready x s where
  descriptor : s.regs.get 8 = Slot.va a 0
  aligned : a.toNat % 4096 = 0

structure Post (s t : State) (a : PAddr) (x : BitVec 32) : Prop where
  ra : t.regs.get 1 = returnPC
  stack : t.regs.get 2 = s.regs.get 2
  descriptor : t.regs.get 8 = Slot.va a 0
  location : t.regs.get 9 = Guard.location
  frame : t.regs.get 10 = Slot.va a 0
  token : t.regs.get 11 = s.regs.get 2 + 39
  caller : t.regs.get 12 = Guard.location
  one : t.regs.get 19 = 1
  keeps : ∀ k : BitVec 5, k ∉ [1,9,10,11,12,19] → t.regs.get k = s.regs.get k
  counter : Word t.mem (physical (Borrow.Guard.counter s.regs)) 4 (x+1)
  writes : Writes s.mem t.mem (physical (Borrow.Guard.counter s.regs)) 4

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (x : BitVec 32) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a x⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Guard
