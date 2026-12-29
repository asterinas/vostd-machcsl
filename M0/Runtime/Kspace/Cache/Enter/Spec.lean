import M0.Runtime.Kspace.Cache.Enter.Code
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! An unborrowed, empty single-page cache triggers a batch refill.
The cache remains exclusively borrowed at the pool entry. -/
namespace M0.Runtime.Kspace.Cache.Enter
open MachCSL M0.Early Allocation Metadata.Borrow Iris
open Report (Word)

def borrowPA := physical Next.cacheSlot
def countPA := physical (KA.frameCache+0x68)

structure Ready (s : State) : Prop where
  cache : s.regs.get 18 = Next.cacheSlot
  size : s.regs.get 8 = 4096
  free : Word s.mem borrowPA 8 0
  empty : Word s.mem countPA 8 0

structure Post (s t : State) : Prop where
  ra : t.regs.get 1 = returnPC
  sp : t.regs.get 2 = s.regs.get 2
  gp : t.regs.get 3 = s.regs.get 3
  alignment : t.regs.get 10 = 4096
  bytes : t.regs.get 11 = 32768
  cache : t.regs.get 18 = Next.cacheSlot
  size : t.regs.get 8 = 4096
  page : t.regs.get 19 = 4096
  held : Word t.mem borrowPA 8 (-1)
  empty : Word t.mem countPA 8 0
  writes : Writes s.mem t.mem borrowPA 8
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13,19] → t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post s)

end M0.Runtime.Kspace.Cache.Enter
