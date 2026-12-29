import M0.Runtime.FrameAllocator.Split.Code
import M0.Runtime.FrameAllocator.Buddy.Range
import M0.Runtime.FrameAllocator.Add.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Check the input before writing the two stack slots below the
callee-save area. The block loop has a first visit with an open
lock and subsequent visits with the lock already held. -/
namespace M0.Runtime.FrameAllocator.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

structure Ready (s : State) (lo bytes : PAddr) : Prop where
  range : Buddy.Range lo bytes
  sp : s.regs.get 2 = Add.sp
  gp : s.regs.get 3 = KA.cpuLocal
  size : s.regs.get 8 = bytes
  base : s.regs.get 9 = lo
  arg : s.regs.get 11 = lo
  disabled : s.regs.get 18 = 0
  space : Walk.StackSpace s.mem
  multiplier : Word s.mem (physical Buddy.factorVA) 8 Buddy.factor

structure Constants (s : State) (first : Bool) (bytes : PAddr) : Prop where
  sp : s.regs.get 2 = Add.sp
  gp : s.regs.get 3 = KA.cpuLocal
  size : s.regs.get 8 = bytes
  set : s.regs.get 9 = Buddy.set
  sum : s.regs.get 18 = Buddy.sumBytes
  flag : s.regs.get 19 = (if first then 2 else 0)
  one : s.regs.get 20 = 1
  bias : s.regs.get 21 = Buddy.bias
  lock : s.regs.get 22 = Buddy.lock
  ones : s.regs.get 23 = Buddy.mask1
  twos : s.regs.get 24 = Buddy.mask2
  fours : s.regs.get 25 = Buddy.mask4
  factor : s.regs.get 27 = Buddy.factor

structure Loop (s : State) (first : Bool) (lo bytes : PAddr) : Prop
    extends Constants s first bytes where
  arg : s.regs.get 11 = lo

structure Post (s t : State) (lo bytes : PAddr) : Prop where
  loop : Loop t true lo bytes
  status : Word t.mem (physical (Add.sp+16)) 8 0
  owner : Word t.mem (physical (Add.sp+8)) 8 Buddy.base
  writes : Writes s.mem t.mem (physical (Add.sp+8)) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (lo bytes : PAddr) : Binary.Contract GF :=
  Segment.contract cpu entry loopPC sites s (fun t => Post s t lo bytes)

end M0.Runtime.FrameAllocator.Split
