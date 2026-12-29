import M0.Runtime.FrameAllocator.Insert.Code
import M0.Runtime.FrameAllocator.Resolve.Spec
import M0.Runtime.FrameAllocator.Add.Spec
import M0.Runtime.FrameAllocator.Buddy.Shift
import M0.Runtime.Metadata.Callee.Frame

namespace M0.Runtime.FrameAllocator.Insert
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Iris

def sp := Add.sp + (-192)
def dst := sp + 16

structure Ready (s : State) (lo : PAddr) (k : Nat) : Prop where
  ret : s.regs.get 1 = returnPC
  spAt : s.regs.get 2 = Add.sp
  gp : s.regs.get 3 = KA.cpuLocal
  set : s.regs.get 10 = Buddy.set
  base : s.regs.get 11 = lo
  order : s.regs.get 12 = BitVec.ofNat 64 k
  small : k < 32
  aligned : lo.toNat % Buddy.chunkBytes k = 0
  space : Walk.StackSpace s.mem

structure Post (s t : State) (lo : PAddr) (k : Nat) : Prop where
  spAt : t.regs.get 2 = sp
  gp : t.regs.get 3 = KA.cpuLocal
  cursor : t.regs.get 9 = Unused.cursor lo
  addr : t.regs.get 11 = Slot.va lo 5
  unused : t.regs.get 12 = -1
  order : t.regs.get 18 = BitVec.ofNat 64 k
  bytes : t.regs.get 19 = Buddy.size k
  set : t.regs.get 27 = Buddy.set
  saved : Callee.Frame.Saved 192 sp s.regs t.mem
  space : Walk.StackSpace t.mem
  trace : ∃ m, Writes s.mem m (physical (sp+88)) 104 ∧ Writes m t.mem (physical dst) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (lo : PAddr) (k : Nat) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t lo k⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Insert
