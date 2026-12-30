import M0.Runtime.Kspace.Pool.Balance.Reacquire.Code
import M0.Runtime.Kspace.Pool.Balance.Proof

/-! A transfer needs the real global lock even though the preceding
allocation used the local pool. After acquiring it, both call sites
publish their guard on the pool's stack and tail-call balance_to. -/
namespace M0.Runtime.Kspace.Pool.Balance.Reacquire
open MachCSL M0.Bare M0.Early Allocation Metadata Metadata.Borrow
open Iris
open Report (Word)

structure Area (m : Memory) (p : Inputs) : Prop where
  lock : p.lock = KA.globalPool
  unlocked : Word m buddyLockPA 4 0
  guardLegal : legal p.cell 8 imageBank = true
  tagLegal : legal (p.cell+8) 1 imageBank = true
  guard : Has m (physical p.cell) 8
  tag : Word m (physical (p.cell+8)) 1 2
  guardLock : apart (physical p.cell) 8 buddyLockPA 4
  tagLock : apart (physical (p.cell+8)) 1 buddyLockPA 4
  apart : M0.apart (physical (p.cell+8)) 1 (physical p.cell) 8

structure Ready (s : State) (p : Inputs) (d : Bool) : Prop extends Value s p d, Area s.mem p

structure Post (s t : State) (p : Inputs) (d : Bool) : Prop where
  args : Dispatch t p d
  keeps : ∀ k : BitVec 5, k ∉ [5,6,10,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  locked : Word t.mem buddyLockPA 4 1
  guard : Word t.mem (physical p.cell) 8 p.lock
  tag : Word t.mem (physical (p.cell+8)) 1 0
  writes : ∃ u v, Writes s.mem u buddyLockPA 4 ∧ Writes u v (physical p.cell) 8 ∧
    Writes v t.mem (physical (p.cell+8)) 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (p : Inputs) (d : Bool) : Binary.Contract GF where
  entry := acquirePC d
  exitPC := transferPC d
  code := rows d
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t p d⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Balance.Reacquire
