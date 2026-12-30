import M0.Runtime.Kspace.Pool.Divide.Code
import M0.Runtime.Kspace.Pool.Split.Spec
import M0.Runtime.Kspace.Pool.Detach.Buckets

/-! The nonempty head has already been detached. Split the block
until its order matches the request, returning one right half to
each skipped empty order. The caller debits the byte total later. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open FrameAllocator.Lists (Model)

open Split (Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)

/-- Every skipped order can consume at most one fresh ID. -/
structure Data (b : BootConfig) (m : Memory) (a : PAddr) (req k : Nat) (model : Model) (base : PAddr) (cap : Nat) : Prop where
  interior : Interior b m a k
  owned : Enlist.Owned b m a k
  stored : Detach.Buckets b m model base cap
  table : Insertion.Table base cap
  track : apart (physical base) (Insertion.bytes cap) trackingPA 16
  pub : Track.Published (Track.region b) m
  space : Walk.StackSpace m
  small : k < cap
  skipped (j : Nat) : req ≤ j → j < k → model.heads j = []
  room : model.source.toNat + (k - req) ≤ 2^63 - 1

structure Ready (b : BootConfig) (s : State) (a sp : PAddr) (req k : Nat) (model : Model) (base : PAddr) (cap : Nat) : Prop
    extends Registers s a sp req k, Data b s.mem a req k model base cap where
  layout : Layout sp
  smaller : req < k
  set : s.regs.get 10 = base
  offset : s.regs.get 17 = BitVec.ofNat 64 k <<< 5
  address : s.regs.get 19 + s.regs.get 11 = a

structure Active (s : State) (a sp : PAddr) (req k : Nat) (base : PAddr) : Prop
    extends Registers s a sp req k where
  address : s.regs.get 19 = a
  list : s.regs.get 22 = Insertion.bucketVA base k + (-32)
  page : s.regs.get 23 = 4096
  method : s.regs.get 24 = Enlist.table
  ref : s.regs.get 25 = -2
  counter : s.regs.get 26 = ListId.address
  limit : s.regs.get 8 = ListId.bound

structure Loop (b : BootConfig) (s : State) (a sp : PAddr) (req k : Nat) (model : Model) (base : PAddr) (cap : Nat) : Prop
    extends Active s a sp req k base, Data b s.mem a req k model base cap where
  layout : Layout sp
  saved : Word s.mem (spill sp) 8 base

structure Effect (b : BootConfig) (a sp : PAddr) (req k : Nat) (m n : Memory) (base : PAddr) : Prop
    extends Shape m n where
  keep : ∀ {q len x}, Word m q len x → apart (spill sp) 24 q len →
    apart (Slot.pa b a 2) 8 q len → apart ListId.counter 8 q len →
    (∀ i, req ≤ i → i < k → apart (Insertion.header base i) 32 q len) →
    (∀ i, req ≤ i → i < k → apart (Slot.pa b (right a i) 0) 64 q len) →
    Word n q len x

structure Post (b : BootConfig) (s t : State) (a sp : PAddr) (req k : Nat) (model : Model) (base : PAddr) (cap : Nat) : Prop
    extends Loop b t a sp req req (distribute a req k model) base cap where
  keeps : Keeps s t
  effect : Effect b a sp req k s.mem t.mem base

theorem Data.bound {b : BootConfig} {m : Memory} {a base : PAddr} {req k cap : Nat}
    {model : Model} (h : Data b m a req k model base cap) : k < 32 :=
  Nat.lt_of_lt_of_le h.small h.table.capacityOK

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (src : Target) (cpu : CPU) (b : BootConfig) (s : State) (a sp : PAddr) (req k : Nat)
    (model : Model) (base : PAddr) (cap : Nat) : Binary.Contract GF where
  entry := entry src
  exitPC := exitPC src
  code := rows src
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a sp req k model base cap⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Divide
