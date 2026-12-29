import M0.Runtime.Kspace.Pool.Windows

/-! A 32 KiB refill on a hart with empty local lists. No global
allocator resources have been consumed at the fallback branch. -/
namespace M0.Runtime.Kspace.Pool
open MachCSL M0.Early Allocation Metadata FrameAllocator Iris
open Report (Word)

def stackPA := physical Miss.stack
def depth := Save.frameSize + (-Miss.frameShift : PAddr).toNat

structure Ready (s : State) : Prop extends Save.Ready s where
  alignment : s.regs.get 10 = 4096
  bytes : s.regs.get 11 = 32768
  free : Word s.mem borrowPA 8 0
  empty : Miss.Empty s.mem

structure Post (s t : State) : Prop where
  miss : t.regs.get 10 = 0
  sp : t.regs.get 2 = stack
  gp : t.regs.get 3 = KA.cpuLocal
  bytes : t.regs.get 8 = 32768
  order : t.regs.get 9 = 3
  lists : t.regs.get 18 = KA.localPool + 8
  one : t.regs.get 19 = 1
  pool : t.regs.get 21 = KA.localPool
  global : t.regs.get 22 = KA.globalPoolSize
  ra : t.regs.get 1 = Order.returnPC
  held : Word t.mem borrowPA 8 (-1)
  tag : Word t.mem tagPA 1 2
  empty : Miss.Empty t.mem
  saved : ∀ x ∈ Save.spills s.regs, Word t.mem (physical x.1) 8 x.2
  shape : Shape s.mem t.mem
  keep : ∀ {a k v}, Word s.mem a k v → apart stackPA depth a k →
    apart borrowPA 8 a k → Word t.mem a k v

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Metadata.Borrow.Segment.contract cpu entry exitPC sites s (Post s)

end M0.Runtime.Kspace.Pool
