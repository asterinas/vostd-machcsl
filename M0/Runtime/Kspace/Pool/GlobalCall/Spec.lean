import M0.Runtime.Kspace.Pool.GlobalCall.Code
import M0.Runtime.Kspace.Pool.Miss.Frame.Spec

/-! No assumption on list contents or the requested nonzero order.
The guard needs just two writable slots of the caller's stack. -/
namespace M0.Runtime.Kspace.Pool.GlobalCall
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

structure Slots (m : Memory) (sp : PAddr) : Prop where
  ptr : legal sp 8 imageBank = true
  tag : legal (sp+8) 1 imageBank = true
  first : Has m (physical sp) 8
  flag : Has m (physical (sp+8)) 1
  adjacent : (physical (sp+8)).toNat = (physical sp).toNat + 8

structure Ready (s : State) (base sp : PAddr) : Prop where
  disabled : s.regs.get 10 = 0
  lock : s.regs.get 11 = base + 8
  global : s.regs.get 22 = base
  stack : s.regs.get 2 = sp
  slots : Slots s.mem sp

structure Guard (s t : State) (base sp : PAddr) : Prop where
  stack : t.regs.get 2 = sp
  lists : t.regs.get 10 = base + 16
  order : t.regs.get 11 = s.regs.get 9
  ra : t.regs.get 1 = returnPC
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11] → t.regs.get k = s.regs.get k
  lock : Word t.mem (physical sp) 8 (base + 8)
  tag : Word t.mem (physical (sp+8)) 1 0
  writes : Writes s.mem t.mem (physical sp) 9

structure Post (s t : State) (base sp : PAddr) : Prop where
  trace : ∃ u, Guard s u base sp ∧ Miss.Frame.Post u t (sp + Miss.frameShift)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp : PAddr) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (fun t => Post s t base sp)

end M0.Runtime.Kspace.Pool.GlobalCall
