import M0.Runtime.Kspace.Cache.Hit.Code
import M0.Runtime.Kspace.Cache.Complete.Spec

/-! The array stores at most twelve single pages. A request for one
page consumes the last occupied slot. Earlier slots and all unrelated
memory are preserved, with no requirement on unused slot contents. -/
namespace M0.Runtime.Kspace.Cache.Hit
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

def length (i : Fin 12) := BitVec.ofNat 64 (i.val+1)
def remaining (i : Fin 12) := BitVec.ofNat 64 i.val
def page (j : Nat) := physical (KA.frameCache + BitVec.ofNat 64 (8*(j+1)))

def Outside (q : PAddr) (n : Nat) :=
  apart Enter.borrowPA 8 q n ∧ apart Enter.countPA 8 q n ∧ apart Feed.counter 8 q n

structure Contents (m : Memory) (xs : List PAddr) : Prop where
  bound : xs.length ≤ 12
  borrow : Word m Enter.borrowPA 8 0
  count : Word m Enter.countPA 8 (BitVec.ofNat 64 xs.length)
  slot : ∀ (j : Nat) (lt : j < xs.length), Word m (page j) 8 xs[j]

structure Caller (r : RegMap) (s : State) (old : PAddr) : Prop where
  cache : s.regs.get 18 = Next.cacheSlot
  size : s.regs.get 8 = 4096
  primary : s.regs.get 3 = KA.cpuLocal
  off : s.regs.get 9 = 0
  stack : s.regs.get 2 + 48 = r.get 2
  saved : Restore.Saved r (s.regs.get 2) s.mem
  apart : ∀ x ∈ Next.allocSave, Outside (physical (s.regs.get 2 + x.2.signExtend 64)) 8
  current : Word s.mem (KA.highPA KA.currentCpu) 4 0
  counter : Word s.mem Feed.counter 8 old

structure Ready (r : RegMap) (s : State) (i : Fin 12) (a old : PAddr) : Prop
    extends Caller r s old where
  free : Word s.mem Enter.borrowPA 8 0
  count : Word s.mem Enter.countPA 8 (length i)
  head : Word s.mem (page i.val) 8 a

structure Post (r : RegMap) (s t : State) (i : Fin 12) (a old : PAddr) : Prop where
  tag : t.regs.get 10 = 1
  payload : t.regs.get 11 = a
  gp : t.regs.get 3 = s.regs.get 3
  restored : ∀ k ∈ [1,2,8,9,18,19], t.regs.get k = r.get k
  other : ∀ k ∈ [20,21,22,23,24,25,26,27], t.regs.get k = s.regs.get k
  borrow : Word t.mem Enter.borrowPA 8 0
  size : Word t.mem Enter.countPA 8 (remaining i)
  count : Word t.mem Feed.counter 8 (old-4096)
  shape : Shape s.mem t.mem
  keep : ∀ {q n x}, Word s.mem q n x → Outside q n → Word t.mem q n x

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) (i : Fin 12) (a old : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC r
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post r s t i a old⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Cache.Hit
