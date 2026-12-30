import M0.Runtime.Kspace.Cache.Hit.Link
import M0.Runtime.Kspace.Next.Request
import M0.Runtime.Kspace.Pool.Transfer.Layout

/-! A one-page allocation on the boot CPU with a nonempty initialized
cache. Both the stack depth and the ordered sequence of pages vary
between calls. Taking the last slot requires no new pool acquisition. -/
namespace M0.Runtime.Kspace.Cache.Request
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer (Slots)
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u v : State} {a : PAddr}
variable {d : Nat} {old : PAddr} {xs : List PAddr} {m n : Memory} {q : RegMap}

def rows := Next.Request.rows ++ Hit.rows
def first (d : Nat) := Slots.first (d-48) 8

structure Room (d : Nat) : Prop where
  align : d % 8 = 0
  lower : 48 ≤ d
  upper : d ≤ initStackSize

structure Stock (m : Memory) (xs : List PAddr) (old : PAddr) : Prop where
  contents : Hit.Contents m xs
  cpu : Word m (KA.highPA KA.currentCpu) 4 0
  count : Word m Feed.counter 8 old

structure Ready (s : State) (d : Nat) (xs : List PAddr) (old : PAddr) : Prop where
  align : s.regs.get 11 ≤ 4096
  size : s.regs.get 12 = 4096
  stack : s.regs.get 2 = Stack.addr d
  gp : s.regs.get 3 = KA.cpuLocal
  room : Room d
  space : Walk.StackSpace s.mem
  stock : Stock s.mem xs old

def Away (d : Nat) (p : PAddr) (k : Nat) :=
  apart (first d) 40 p k ∧ Hit.Outside p k

structure Post (s t : State) (d : Nat) (xs : List PAddr) (a old : PAddr) : Prop where
  tag : t.regs.get 10 = 1
  payload : t.regs.get 11 = a
  kept : ∀ k : BitVec 5, k ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] → t.regs.get k = s.regs.get k
  stock : Stock t.mem xs (old-4096)
  shape : Shape s.mem t.mem
  keep : ∀ {p k v}, Word s.mem p k v → Away d p k → Word t.mem p k v

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (xs : List PAddr) (a old : PAddr) : Binary.Contract GF where
  entry := Next.allocator
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d xs a old⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Cache.Request
