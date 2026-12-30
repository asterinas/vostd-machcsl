import M0.Runtime.Kspace.Table.Lock.Code
import M0.Runtime.Metadata.Fill.StoreAt
import M0.Runtime.Allocation.Frame

/-! The word may carry arbitrary non-lock bytes. Both addresses and
the continuation come from the caller. Only the first byte is changed
even when sign extension of LR.W.AQ sets the high bits of the register. -/
namespace M0.Runtime.Kspace.Table.Lock
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris
open Report (Word)

structure Ready (s : State) (va pa : PAddr) (x : BitVec 32) : Prop where
  address : s.regs.get 10 + 4 = va
  word : Word s.mem pa 4 x
  clear : x &&& 255 = 0

structure Post (s t : State) (pa : PAddr) (x : BitVec 32) : Prop where
  word : Word t.mem pa 4 (x ^^^ 1)
  writes : Writes s.mem t.mem pa 4
  keeps : ∀ k : BitVec 5, k ∉ [5,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  frame : t.regs.get 10 = s.regs.get 10
  ra : t.regs.get 1 = s.regs.get 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (pa : PAddr) (x : BitVec 32) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t pa x⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Lock
