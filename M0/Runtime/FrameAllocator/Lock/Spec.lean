import M0.Runtime.FrameAllocator.Lock.Code
import M0.Runtime.FrameAllocator.Choose.Spec
import M0.Runtime.FrameAllocator.Buddy.Block

/-! Recording the incoming flag prevents the lock bypass from
appearing as a fresh acquisition. On that path memory is unchanged. -/
namespace M0.Runtime.FrameAllocator.Lock
open MachCSL M0.Early Allocation Metadata.Borrow Iris
open Report (Word)

structure Ready (s : State) (first : Bool) (lo bytes : PAddr) : Prop where
  loop : Split.Loop s first lo bytes
  index : s.regs.get 12 = BitVec.ofNat 64 (Buddy.order lo bytes)
  prior : Word s.mem (buddyPA+8) 4 (if first then 0 else 1)

structure Post (s t : State) (first : Bool) (lo bytes : PAddr) : Prop where
  loop : Split.Loop t false lo bytes
  index : t.regs.get 12 = BitVec.ofNat 64 (Buddy.order lo bytes)
  locked : Word t.mem (buddyPA+8) 4 1
  writes : Writes s.mem t.mem (buddyPA+8) 4
  bypass : first = false → t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (first : Bool) (lo bytes : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t first lo bytes⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Lock
