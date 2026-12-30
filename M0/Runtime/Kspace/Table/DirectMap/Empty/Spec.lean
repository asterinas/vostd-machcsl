import M0.Runtime.Kspace.Table.DirectMap.Empty.Code
import M0.Runtime.Kspace.Table.DirectMap.Drop.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! The guard check only reads four words relative to the current SP.
No condition is imposed on inactive descriptor pointers. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Empty
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris

structure Ready (s : State) (d : Nat) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  empty : ∀ i < 4, PadIntegral.Read imageBank s.mem (Drop.tag d i) 8 0

structure Post (s t : State) : Prop where
  zero : t.regs.get 10 = 0
  keeps : ∀ k : BitVec 5, k ≠ 10 → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post s)

end M0.Runtime.Kspace.Table.DirectMap.Empty
