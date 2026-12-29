import M0.Runtime.FrameAllocator.Choose.Code
import M0.Runtime.FrameAllocator.Split.Spec
import M0.Runtime.Metadata.Scan.Route

/-! The order calculation neither accesses the free list nor
changes the loop registers. It can be reused while holding the lock. -/
namespace M0.Runtime.FrameAllocator.Choose
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris

structure Ready (s : State) (first : Bool) (lo bytes : PAddr) : Prop where
  loop : Split.Loop s first lo bytes
  range : Buddy.Range lo bytes
  lookup : lo ≠ 0 → ∃ byte : BitVec 8,
    PadIntegral.Read imageBank s.mem (Buddy.hash (-lo &&& lo)+Buddy.tableVA) 1 byte ∧
    byte.setWidth 64 = lo.ctz

structure Post (s t : State) (first : Bool) (lo bytes : PAddr) : Prop where
  loop : Split.Loop t first lo bytes
  index : t.regs.get 12 = BitVec.ofNat 64 (Buddy.order lo bytes)
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (first : Bool) (lo bytes : PAddr) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (fun t => Post s t first lo bytes)

end M0.Runtime.FrameAllocator.Choose
