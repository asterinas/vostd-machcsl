import M0.Runtime.Kspace.Pool.Remove.Code
import M0.Runtime.FrameAllocator.Lists.Transport

/-! Remove a head for an arbitrary requested and selected order.
The release of the descriptor and the debit of the byte total occur
later. At this boundary the detached head still owns its metadata. -/
namespace M0.Runtime.Kspace.Pool.Remove
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PushFront (field)

def backPA (b : BootConfig) (k : Nat) : List PAddr → PAddr
  | [] => field k 8
  | y::_ => Slot.pa b y 1

structure Ready (b : BootConfig) (s : State) (req k : Nat) (a : PAddr)
    (xs : List PAddr) (id : PAddr) : Prop where
  requested : s.regs.get 9 = BitVec.ofNat 64 req
  selected : s.regs.get 18 = BitVec.ofNat 64 k
  set : s.regs.get 10 = Buddy.set
  le : req ≤ k
  small : k < 32
  bucket : Lists.Bucket b s.mem k id (a :: xs)

structure Effect (b : BootConfig) (k : Nat) (a : PAddr) (xs : List PAddr) (m n : Memory) :
    Prop extends Shape m n where
  keep : ∀ {q len value}, Word m q len value → apart (field k 0) 8 q len →
    apart (backPA b k xs) 8 q len → apart (Slot.pa b a 0) 16 q len →
    apart (field k 16) 8 q len → apart (Slot.pa b a 7) 8 q len → Word n q len value

structure Post (b : BootConfig) (s t : State) (req k : Nat) (a : PAddr)
    (xs : List PAddr) (id : PAddr) : Prop where
  requested : t.regs.get 9 = BitVec.ofNat 64 req
  selected : t.regs.get 18 = BitVec.ofNat 64 k
  set : t.regs.get 10 = Buddy.set
  offset : t.regs.get 17 = BitVec.ofNat 64 k <<< 5
  cursor : t.regs.get 20 = Unused.cursor a
  bias : t.regs.get 19 = 1 <<< 51
  shifted : t.regs.get 11 = Unused.cursor a <<< 6
  address : t.regs.get 19 + t.regs.get 11 = a
  minusOne : t.regs.get 21 = -1
  keeps : ∀ i : BitVec 5, i ∉ [11,12,13,14,15,16,17,19,20,21] → t.regs.get i = s.regs.get i
  frame : Slot.Frame b a
  aligned : a.toNat % Buddy.chunkBytes k = 0
  owned : Enlist.Owned b t.mem a k
  bucket : Lists.Bucket b t.mem k id xs
  effect : Effect b k a xs s.mem t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (req k : Nat) (a : PAddr)
    (xs : List PAddr) (id : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC req k
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t req k a xs id⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Remove
