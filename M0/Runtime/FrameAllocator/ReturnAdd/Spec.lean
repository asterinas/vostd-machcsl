import M0.Runtime.FrameAllocator.ReturnAdd.Code
import M0.Runtime.FrameAllocator.Buddy.Address
import M0.Runtime.FrameAllocator.Add.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Copy the total into the public size field, then release the
allocator lock. The protected count and every callee-save slot
remain unchanged across both stores. -/
namespace M0.Runtime.FrameAllocator.ReturnAdd
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Iris
open Report (Word)

abbrev totalPA := Buddy.totalPA

/-- The compiled release addresses the lock from the independently
linked size symbol. Check that their signed displacement fits the SB. -/
def lockOffset := (Buddy.lock - Buddy.base).truncate 12

structure Ready (r : RegMap) (s : State) (total : PAddr) : Prop where
  sp : s.regs.get 2 = Add.sp
  zero : s.regs.get 19 = 0
  gp : s.regs.get 3 = KA.cpuLocal
  saved : Callee.Saved Add.sp r s.mem
  ra : r.get 1 = Feed.returnPC
  stack : r.get 2 = Take.stack
  status : Word s.mem (physical (Add.sp+16)) 8 0
  owner : Word s.mem (physical (Add.sp+8)) 8 Buddy.base
  locked : Word s.mem buddyLockPA 4 1
  size : Has s.mem buddySizePA 8
  count : Word s.mem totalPA 8 total

structure Post (r : RegMap) (s t : State) (total : PAddr) : Prop where
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  sp : t.regs.get 2 = Take.stack
  gp : t.regs.get 3 = KA.cpuLocal
  published : Word t.mem buddySizePA 8 total
  unlocked : Word t.mem buddyLockPA 4 0
  count : Word t.mem totalPA 8 total
  writes : ∃ m, Writes s.mem m buddySizePA 8 ∧ Writes m t.mem buddyLockPA 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) (total : PAddr) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (fun t => Post r s t total)

end M0.Runtime.FrameAllocator.ReturnAdd
