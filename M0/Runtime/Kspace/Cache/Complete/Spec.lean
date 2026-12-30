import M0.Runtime.Kspace.Cache.Batch.Spec
import M0.Runtime.Kspace.Cache.Debit.Spec
import M0.Runtime.Kspace.Cache.Restore.Spec

/-! From the pool return to the caller of GlobalFrameAllocator::alloc.
The boot CPU may have arbitrary register saves, remaining free bytes
and allocation result. Only success decrements free memory. -/
namespace M0.Runtime.Kspace.Cache.Complete
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def rows := Batch.rows ++ Debit.rows ++ Restore.rows
def extra := Batch.rows ++ Debit.extra ++ Restore.rows

theorem length : extra.length = 56 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

def Outside (p : PAddr) (n : Nat) :=
  apart (physical KA.frameCache) 112 p n ∧ apart Feed.counter 8 p n

structure Ready (r : RegMap) (s : State) (a old : PAddr) (hit : Bool) : Prop where
  cache : Batch.Ready s KA.frameCache a hit
  primary : s.regs.get 3 = KA.cpuLocal
  size : s.regs.get 8 = 4096
  off : s.regs.get 9 = 0
  stack : s.regs.get 2 + 48 = r.get 2
  saved : Restore.Saved r (s.regs.get 2) s.mem
  apart : ∀ x ∈ Next.allocSave, Outside (physical (s.regs.get 2 + x.2.signExtend 64)) 8
  current : Word s.mem (KA.highPA KA.currentCpu) 4 0
  count : Word s.mem Feed.counter 8 old

structure Post (r : RegMap) (s t : State) (a old : PAddr) (hit : Bool) : Prop where
  tag : t.regs.get 10 = if hit then 1 else 0
  payload : t.regs.get 11 = a
  gp : t.regs.get 3 = s.regs.get 3
  restored : ∀ k ∈ [1,2,8,9,18,19], t.regs.get k = r.get k
  other : ∀ k ∈ [20,21,22,23,24,25,26,27], t.regs.get k = s.regs.get k
  borrow : Word t.mem Enter.borrowPA 8 0
  size : Word t.mem Enter.countPA 8 (if hit then 7 else 0)
  slots : hit = true → ∀ i, Word t.mem (physical (pageVA KA.frameCache i)) 8 (Batch.value a i)
  count : Word t.mem Feed.counter 8 (if hit then old-4096 else old)
  shape : Shape s.mem t.mem
  keep : ∀ {p n x}, Word s.mem p n x → Outside p n → Word t.mem p n x
  unchanged : hit = false → Writes s.mem t.mem Enter.borrowPA 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) (a old : PAddr) (hit : Bool) : Binary.Contract GF where
  entry := Batch.entry
  exitPC := Restore.exitPC r
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post r s t a old hit⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Cache.Complete
