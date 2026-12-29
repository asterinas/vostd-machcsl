import M0.Runtime.FrameAllocator.Chunk.Code
import M0.Runtime.FrameAllocator.Lock.Spec

/-! The insertion receives an aligned, maximal block. The caller's s0
and s10 retain the remaining size and the following address respectively. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Buddy (order)

def length (lo bytes : PAddr) := Buddy.size (order lo bytes)
def following (lo bytes : PAddr) := length lo bytes + lo
def rest (lo bytes : PAddr) := bytes - length lo bytes

structure Ready (s : State) (lo bytes : PAddr) : Prop where
  range : Buddy.Range lo bytes
  loop : Split.Loop s false lo bytes
  index : s.regs.get 12 = BitVec.ofNat 64 (order lo bytes)
  space : Walk.StackSpace s.mem
  locked : Report.Word s.mem buddyLockPA 4 1

structure Post (s t : State) (lo bytes : PAddr) : Prop where
  saved : Split.Loop t false lo (rest lo bytes)
  nextAt : t.regs.get 26 = following lo bytes
  ret : t.regs.get 1 = returnPC
  set : t.regs.get 10 = Buddy.set
  index : t.regs.get 12 = BitVec.ofNat 64 (order lo bytes)
  space : Walk.StackSpace t.mem
  locked : Report.Word t.mem buddyLockPA 4 1
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (lo bytes : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t lo bytes⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Chunk
