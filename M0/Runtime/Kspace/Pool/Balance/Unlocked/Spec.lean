import M0.Runtime.Kspace.Pool.Balance.Unlocked.Code
import M0.Runtime.Kspace.Pool.Balance.Spec
import M0.Runtime.Kspace.Pool.Return.Spec

/-! If no transfer is selected, the lock remains untouched and the
caller can immediately release its local pool borrow. -/
namespace M0.Runtime.Kspace.Pool.Balance.Unlocked
open MachCSL M0.Early Allocation Metadata Iris
open PadIntegral (Read)

structure Ready (s : State) (p : Inputs) : Prop where
  pool : s.regs.get 10 = p.pool
  slot : s.regs.get 11 = p.cell
  tag : Read imageBank s.mem (p.cell+8) 1 p.flag
  free : p.flag = 2
  amount : Read imageBank s.mem KA.globalPoolSize 8 p.total
  count : Read imageBank s.mem KA.numCpus 4 p.cpus
  positive : p.cpus.setWidth 64 ≠ 0
  available : Read imageBank s.mem (p.pool+0x240) 8 p.held

structure Caller (s : State) (p : Inputs) : Prop extends Ready s p where
  stack : s.regs.get 2 = p.cell
  ra : s.regs.get 1 = BalanceCall.returnPC

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (p : Inputs) : Binary.Contract GF where
  entry := entry
  exitPC := Return.entry
  code := returnRows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t p⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Balance.Unlocked
