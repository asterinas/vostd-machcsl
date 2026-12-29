import M0.Runtime.FrameAllocator.PushFront.Spec
import M0.Runtime.FrameAllocator.PushFront.More.Code

namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

structure Occupied (b : BootConfig) (m : Memory) (k : Nat)
    (prev id len total tail : PAddr) : Prop where
  head : Word m (field k 0) 8 (Unused.cursor prev)
  tail : Word m (field k 8) 8 tail
  length : Word m (field k 16) 8 len
  id : Word m (field k 24) 8 id
  total : Word m totalPA 8 total
  prev : Word m (Slot.pa b prev 1) 8 0

structure Ready (b : BootConfig) (r : RegMap) (s : State) (lo : PAddr) (k : Nat)
    (prev id len total tail : PAddr) : Prop where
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
  prior : Slot.Frame b prev
  diff : lo ≠ prev
  list : Occupied b s.mem k prev id len total tail
  nonzero : id ≠ 0

structure Effect (b : BootConfig) (lo prev : PAddr) (k : Nat) (m n : Memory) : Prop
    extends Shape m n where
  keep : ∀ {p len value}, Word m p len value →
    apart (slot k) 32 p len → apart totalPA 8 p len →
    apart (Slot.pa b lo 0) 64 p len → apart (Slot.pa b prev 1) 8 p len → Word n p len value

structure Post (b : BootConfig) (r : RegMap) (s t : State) (lo : PAddr)
    (k : Nat) (prev id len total tail : PAddr) : Prop where
  regs : ∀ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get i = r.get i
  sp : t.regs.get 2 = Add.sp
  gp : t.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace t.mem
  list : Occupied b t.mem k lo id (len+1) (total + Buddy.size k) tail
  first : Word t.mem (Slot.pa b lo 0) 8 (Unused.cursor prev)
  second : Word t.mem (Slot.pa b prev 1) 8 (Unused.cursor lo)
  order : Word t.mem (Slot.pa b lo 2) 8 (BitVec.ofNat 64 k)
  tag : Word t.mem (Slot.pa b lo 7) 8 id
  ref : Word t.mem (Slot.pa b lo 5) 8 (-2)
  vtable : Word t.mem (Slot.pa b lo 6) 8 Enlist.table
  effect : Effect b lo prev k s.mem t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (r : RegMap) (s : State) (lo : PAddr)
    (k : Nat) (prev id len total tail : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b r s t lo k prev id len total tail⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.PushFront.More
