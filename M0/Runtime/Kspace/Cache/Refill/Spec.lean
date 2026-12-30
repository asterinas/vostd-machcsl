import M0.Runtime.Kspace.Cache.Request.Layout
import M0.Runtime.Kspace.Cache.Enter.Spec
import M0.Runtime.Kspace.Pool.Save.Spec
import M0.Runtime.Kspace.Pool.Borrow.Spec
import M0.Runtime.Kspace.Pool.Order.Spec
import M0.Runtime.Kspace.Pool.Miss.Frame.Spec
import M0.Runtime.Kspace.Pool.Miss.Search.Spec

/-! The second and subsequent cache refills can arrive at any caller
depth. The local pool need not be empty. Its count words are consumed
later by the separate first-nonempty search. -/
namespace M0.Runtime.Kspace.Cache.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Pool.Transfer (Slots)
open Report (Word)

def entry := Next.allocator
def exitPC := Pool.Miss.Search.entry
def rows := Next.Request.rows ++ Enter.rows ++ Pool.Save.rows ++ Pool.Borrow.rows ++
  Pool.Order.rows ++ Pool.Miss.Frame.rows

def allocatorSP (d : Nat) := Stack.addr (d-48)
def poolSP (d : Nat) := Stack.addr (d-192)
def localSP (d : Nat) := Stack.addr (d-384)
def poolFirst (d : Nat) := Slots.first (d-192) 80
def stamp (d : Nat) := physical (poolSP d + 8)
def localFirst (d : Nat) := Callee.Frame.first Pool.Miss.Frame.frameSize (localSP d)
def base := KA.localPool + 8

structure Room (d : Nat) : Prop extends Request.Room d where
  low : 384 ≤ d

structure Ready (s : State) (d : Nat) : Prop where
  align : s.regs.get 11 ≤ 4096
  size : s.regs.get 12 = 4096
  stack : s.regs.get 2 = Stack.addr d
  gp : s.regs.get 3 = KA.cpuLocal
  room : Room d
  space : Walk.StackSpace s.mem
  free : Word s.mem Enter.borrowPA 8 0
  empty : Word s.mem Enter.countPA 8 0
  pool : Word s.mem Pool.borrowPA 8 0

def PoolSaved (d : Nat) (r : RegMap) (m : Memory) :=
  ∀ i ∈ Pool.Save.slots, PadIntegral.Read imageBank m (poolSP d + i.2.signExtend 64) 8 (r.get i.1)

structure Saved (s t : State) (d : Nat) : Prop where
  sp : t.regs.get 2 = poolSP d
  gp : t.regs.get 3 = KA.cpuLocal
  alignment : t.regs.get 10 = s.regs.get 10
  bytes : t.regs.get 8 = s.regs.get 11
  pool : t.regs.get 21 = KA.localPool
  upper : ∀ k ∈ [23,24,25,26,27], t.regs.get k = s.regs.get k
  saved : PoolSaved d s.regs t.mem
  writes : Writes s.mem t.mem (poolFirst d) 64

structure Trace (s t : State) (d : Nat) : Prop where
  steps : ∃ u v w x y, Next.Request.Post s u ∧ Enter.Post u v ∧ Saved v w d ∧
    Pool.Borrow.Post w x (poolSP d) ∧ Pool.Order.Post x y ∧
    (∀ k ∈ [23,24,25,26,27], y.regs.get k = x.regs.get k) ∧
    Pool.Miss.Frame.Post y t (localSP d)

structure Post (s t : State) (d : Nat) : Prop extends Trace s t d where
  sp : t.regs.get 2 = localSP d
  gp : t.regs.get 3 = KA.cpuLocal
  order : t.regs.get 9 = 3
  pool : t.regs.get 10 = base
  space : Walk.StackSpace t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Cache.Refill
