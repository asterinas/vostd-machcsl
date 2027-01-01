import M0.Runtime.Kspace.Table.Largest.Code
import M0.Runtime.Kspace.Table.DirectMap.Header

/-! largest_pages accepts aligned physical and virtual bases and a
nonempty length whose virtual end is representable. The constructor
stores three iterator words and leaves the page-size choice to next. -/
namespace M0.Runtime.Kspace.Table.Largest
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

open Iris

def sp (d : Nat) := Stack.addr (d-16)
def output (o : Nat) (pa va n : PAddr) : Stores :=
  [(Stack.addr o + 0,n),(Stack.addr o + 8,va),(Stack.addr o + 16,pa)]

structure Layout (d o : Nat) : Prop where
  aligned : d % 8 = 0
  room : 16 ≤ d
  dest : o % 8 = 0
  above : d ≤ o
  fits : o + 24 ≤ initStackSize

structure Valid (pa va n : PAddr) : Prop where
  virtualAligned : va.toNat % 4096 = 0
  physicalAligned : pa.toNat % 4096 = 0
  multiple : n.toNat % 4096 = 0
  kernel : 0xffff800000000000 ≤ va.toNat
  ordered : va.toNat < (n + va).toNat

structure Ready (s : State) (d o : Nat) (pa va n : PAddr) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  result : s.regs.get 10 = Stack.addr o
  first : s.regs.get 11 = va
  start : s.regs.get 12 = pa
  size : s.regs.get 13 = n
  layout : Layout d o
  valid : Valid pa va n

structure Iterator (m : Memory) (o : Nat) (pa va n : PAddr) : Prop where
  left : Read imageBank m (Stack.addr o) 8 n
  virtualAt : Read imageBank m (Stack.addr o + 8) 8 va
  physicalAt : Read imageBank m (Stack.addr o + 16) 8 pa

structure Post (s t : State) (d o : Nat) (pa va n : PAddr) : Prop where
  iter : Iterator t.mem o pa va n
  stack : t.regs.get 2 = Stack.addr d
  space : Walk.StackSpace t.mem
  kept : ∀ k : BitVec 5, k ∉ [2,14,15] → t.regs.get k = s.regs.get k
  edits : ∃ m, Writes s.mem m (physical (sp d)) 16 ∧ Writes m t.mem (physical (Stack.addr o)) 24

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d o : Nat) (pa va n : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d o pa va n⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Largest
