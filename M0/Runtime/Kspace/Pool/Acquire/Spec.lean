import M0.Runtime.Kspace.Pool.Acquire.Code
import M0.Runtime.Allocation.Frame
import MachCSL.Binary.Function

/-! Lock any pool whose lock word sits eight bytes after the size
pointer. The input word is zero, including its three padding bytes.
The only affected memory is the four-byte atomic operand. -/
namespace M0.Runtime.Kspace.Pool.Acquire
open MachCSL M0.Early M0.Mapped Allocation Iris
open Report (Word)

abbrev Supported (lock : PAddr) :=
  lock.toNat % 4 = 0 ∧ kernelWindow.contains (KA.highPA lock) 4 ∧
  (KA.highPA lock).toNat % 4 = 0 ∧ 0xffffffff80200000 ≤ lock.toNat ∧
  lock.toNat < 0xffffffff80400000 ∧ phys lock = KA.highPA lock

structure Ready (s : State) (base : PAddr := KA.globalPoolSize) : Prop where
  global : s.regs.get 22 = base
  unlocked : Word s.mem (KA.highPA (base + 8)) 4 0
  supported : Supported (base + 8)

structure Post (s t : State) (base : PAddr := KA.globalPoolSize) : Prop where
  disabled : t.regs.get 10 = 0
  lock : t.regs.get 11 = base + 8
  one : t.regs.get 12 = 1
  clear : t.regs.get 13 = 0
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12,13] → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem (KA.highPA (base + 8)) 4
  locked : Word t.mem (KA.highPA (base + 8)) 4 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base : PAddr := KA.globalPoolSize) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t base⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Acquire
