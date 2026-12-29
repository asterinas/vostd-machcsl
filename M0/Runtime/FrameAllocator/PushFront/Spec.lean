import M0.Runtime.FrameAllocator.PushFront.Code
import M0.Runtime.FrameAllocator.ListId.Spec
import M0.Runtime.FrameAllocator.Enlist.Spec
import M0.Runtime.FrameAllocator.Buddy.Block

/-! Insertion into any empty order with a known current ID. If a
probe already assigned the ID, insertion reuses it. Otherwise the
counter still contains the prospective ID. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

def slot (k : Nat) := physical (Buddy.buddyVA k)
def totalPA := physical (Buddy.set+0x400)
def field (k : Nat) (off : PAddr) := physical (Buddy.buddyVA k+off)

structure Ready (b : BootConfig) (r : RegMap) (s : State) (lo : PAddr) (k : Nat)
    (assigned : Bool) (id : PAddr := 1) (total : PAddr := 0) : Prop where
  sp : s.regs.get 2 = Insert.sp
  gp : s.regs.get 3 = KA.cpuLocal
  cursor : s.regs.get 9 = Unused.cursor lo
  size : s.regs.get 19 = Buddy.size k
  set : s.regs.get 27 = Buddy.set
  saved : Callee.Frame.Saved 192 Insert.sp r s.mem
  ret : r.get 1 = Insert.returnPC
  stack : r.get 2 = Add.sp
  space : Walk.StackSpace s.mem
  frame : Slot.Frame b lo
  small : k < 32
  owned : Enlist.Owned b s.mem lo k
  vacant : Buddy.Vacant s.mem k (if assigned then id else 0) total
  counter : Word s.mem ListId.counter 8 (if assigned then id+1 else id)

structure Singleton (b : BootConfig) (m : Memory) (lo : PAddr) (k : Nat)
    (id total : PAddr) : Prop where
  head : Word m (field k 0) 8 (Unused.cursor lo)
  tail : Word m (field k 8) 8 (Unused.cursor lo)
  length : Word m (field k 16) 8 1
  identity : Word m (field k 24) 8 id
  amount : Word m totalPA 8 (total + Buddy.size k)
  counter : Word m ListId.counter 8 (id+1)
  first : Word m (Slot.pa b lo 0) 8 0
  second : Word m (Slot.pa b lo 1) 8 0
  order : Word m (Slot.pa b lo 2) 8 (BitVec.ofNat 64 k)
  tag : Word m (Slot.pa b lo 7) 8 id
  ref : Word m (Slot.pa b lo 5) 8 (-2)
  vtable : Word m (Slot.pa b lo 6) 8 Enlist.table

structure Effect (b : BootConfig) (lo : PAddr) (k : Nat) (m n : Memory) : Prop
    extends Shape m n where
  keep : ∀ {p len value}, Word m p len value →
    apart ListId.counter 8 p len → apart (slot k) 32 p len →
    apart totalPA 8 p len → apart (Slot.pa b lo 0) 64 p len → Word n p len value

structure Post (b : BootConfig) (r : RegMap) (s t : State) (lo : PAddr)
    (k : Nat) (id total : PAddr) : Prop where
  regs : ∀ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get i = r.get i
  sp : t.regs.get 2 = Add.sp
  gp : t.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace t.mem
  list : Singleton b t.mem lo k id total
  effect : Effect b lo k s.mem t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (r : RegMap) (s : State) (lo : PAddr)
    (k : Nat) (id total : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b r s t lo k id total⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.PushFront
