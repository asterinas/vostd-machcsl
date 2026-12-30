import M0.Runtime.Kspace.Table.Cursor.Code
import M0.Runtime.Kspace.Pool.Transfer.Layout
import M0.Runtime.FrameAllocator.Buddy.Range
import M0.Runtime.Metadata.Borrow.Guard.Spec
import M0.Runtime.Metadata.Borrow.Slot.Spec

/-! The cursor is requested on the direct-map interval. The returned
root and the two endpoints are stored in disjoint caller slots. The
CPU-local preemption count is arbitrary on entry. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris

structure Range (limit : PAddr) : Prop where
  low : 2^30 ≤ limit.toNat
  high : limit.toNat < 2^47
  aligned : limit.toNat % 4096 = 0

structure Room (d : Nat) : Prop where
  aligned : d % 8 = 0
  upper : d + 328 ≤ initStackSize

def wide (limit : PAddr) := decide (2^39 ≤ limit.toNat)
def level (limit : PAddr) : PAddr := if wide limit then 4 else 3

structure Ready (s : State) (root limit : PAddr) (x : BitVec 32) (d : Nat) : Prop where
  room : Room d
  stack : s.regs.get 2 = Stack.addr d
  gp : s.regs.get 3 = KA.cpuLocal
  frame : s.regs.get 10 = Slot.va root 0
  space : Walk.StackSpace s.mem
  counter : Word s.mem (physical KA.preemptInfo) 4 x
  maximum : Word s.mem (physical KA.maxPaddr) 8 limit
  range : Range limit

structure Args (s : State) (root limit : PAddr) (d : Nat) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  result : s.regs.get 10 = Stack.addr d + 208
  table : s.regs.get 11 = Stack.addr d
  token : s.regs.get 12 = Stack.addr d + 327
  location : s.regs.get 13 = Cursor.location
  interval : s.regs.get 14 = Stack.addr d + 32
  order : s.regs.get 15 = level limit
  ra : s.regs.get 1 = returnPC
  frame : Word s.mem (physical (Stack.addr d)) 8 (Slot.va root 0)
  first : Word s.mem (physical (Stack.addr d + 32)) 8 (direct 0)
  last : Word s.mem (physical (Stack.addr d + 40)) 8 (direct limit)
  range : Range limit

structure Post (s t : State) (root limit : PAddr) (x : BitVec 32) (d : Nat) : Prop
    extends Args t root limit d where
  savedRoot : t.regs.get 8 = Slot.va root 0
  savedLimit : t.regs.get 19 = limit
  savedEnd : t.regs.get 21 = direct limit
  keeps : ∀ k : BitVec 5, k ∉ [1,8,10,11,12,13,14,15,19,21] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  counter : Word t.mem (physical KA.preemptInfo) 4 (x + 1)
  edits : ∃ m n, Writes s.mem m (physical (Stack.addr d)) 8 ∧
    Writes m n (physical KA.preemptInfo) 4 ∧ Writes n t.mem (physical (Stack.addr d + 32)) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (root limit : PAddr) (x : BitVec 32) (d : Nat) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t root limit x d⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Cursor
