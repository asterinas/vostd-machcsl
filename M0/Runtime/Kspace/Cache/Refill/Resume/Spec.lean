import M0.Runtime.Kspace.Cache.Refill.Held
import M0.Runtime.Kspace.Pool.Return.Spec
import M0.Runtime.Kspace.Cache.Complete.Spec

/-! After balancing, the common return from the pool releases its
borrow. The cache either stores the other seven pages and charges
one page, or returns failure. Both resume the actual saved caller. -/
namespace M0.Runtime.Kspace.Cache.Refill.Resume
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

def entry := Pool.Return.entry
def rows := Pool.Return.rows ++ Complete.rows
def exitPC (s : State) := Restore.exitPC s.regs

structure Ready (s u : State) (r : RegMap) (d : Nat) (old a : PAddr) (hit : Bool) : Prop where
  caller : Caller s r d
  saved : Suspended s.regs r d u.mem
  room : Room d
  stack : s.regs.get 2 = Stack.addr d
  sp : u.regs.get 2 = poolSP d
  gp : u.regs.get 3 = KA.cpuLocal
  pool : u.regs.get 21 = KA.localPool
  tag : u.regs.get 19 = if hit then 1 else 0
  payload : hit = true → u.regs.get 20 = a
  upper : ∀ i ∈ [23,24,25,26,27], u.regs.get i = r.get i
  empty : Word u.mem Enter.countPA 8 0
  current : Word u.mem (KA.highPA KA.currentCpu) 4 0
  count : Word u.mem Feed.counter 8 old
  slots : hit = true → ∀ i, Has u.mem (physical (pageVA KA.frameCache i)) 8

structure Post (s u t : State) (old a : PAddr) (hit : Bool) : Prop where
  tag : t.regs.get 10 = if hit then 1 else 0
  payload : hit = true → t.regs.get 11 = a
  gp : t.regs.get 3 = KA.cpuLocal
  regs : ∀ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get i = s.regs.get i
  shape : Shape u.mem t.mem
  keep : ∀ {q k x}, Word u.mem q k x → apart Pool.borrowPA 8 q k →
    Complete.Outside q k → Word t.mem q k x
  released : Word t.mem Pool.borrowPA 8 0
  borrow : Word t.mem Enter.borrowPA 8 0
  size : Word t.mem Enter.countPA 8 (if hit then 7 else 0)
  count : Word t.mem Feed.counter 8 (if hit then old - 4096 else old)
  slots : hit = true → ∀ i, Word t.mem (physical (pageVA KA.frameCache i)) 8 (Batch.value a i)
  trace : ∃ r v, Pool.Return.Post r u v KA.localPool ∧
    Complete.Post s.regs v t (v.regs.get 11) old hit

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s u : State) (old a : PAddr) (hit : Bool) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC s
  code := rows
  pre := u.own cpu
  post := iprop% ∃ t : State, ⌜Post s u t old a hit⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Cache.Refill.Resume
