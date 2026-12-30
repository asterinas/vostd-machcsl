import M0.Runtime.Kspace.Pool.Split.Code
import M0.Runtime.Kspace.Pool.Split.Interior

/-! The nonempty head has already been detached. Split the block
until its order matches the request, returning one right half to
each skipped empty order. The caller debits the byte total later. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open FrameAllocator.Lists (Model)

def distribute (a : PAddr) (req : Nat) : Nat → Model → Model
  | 0, m => m
  | i+1, m =>
    if req ≤ i then distribute a req i (Stock.insert m (right a i) i) else m

theorem distribute_done (a : PAddr) (req : Nat) (m : Model) :
    distribute a req req m = m := by
  cases req <;> simp [distribute,Nat.not_succ_le_self]

def dst (sp : PAddr) := sp + 16
def spill (sp : PAddr) := physical (sp+8)

structure Layout (sp : PAddr) : Prop where
  save : legal (sp+8) 8 imageBank = true
  tag : legal (dst sp) 1 imageBank = true
  err : legal (dst sp+1) 1 imageBank = true
  value : legal (dst sp+8) 8 imageBank = true
  covered : [sp+8,dst sp,dst sp+1,dst sp+8].all (fun v =>
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8) = true
  start : (physical (dst sp)).toNat = (spill sp).toNat + 8
  second : (physical (dst sp+1)).toNat = (physical (dst sp)).toNat + 1
  last : (physical (dst sp+8)).toNat = (physical (dst sp)).toNat + 8
  below : (spill sp).toNat + 24 ≤ initRoPA.toNat

/-- Every skipped order can consume at most one fresh ID. -/
structure Data (b : BootConfig) (m : Memory) (a : PAddr) (req k : Nat) (model : Model) : Prop where
  interior : Interior b m a k
  owned : Enlist.Owned b m a k
  stored : Stock.Buckets b m model
  pub : Track.Published (Track.region b) m
  space : Walk.StackSpace m
  small : k < 32
  skipped (j : Nat) : req ≤ j → j < k → model.heads j = []
  room : model.source.toNat + (k - req) ≤ 2^63 - 1

structure Registers (s : State) (a sp : PAddr) (req k : Nat) : Prop where
  spAt : s.regs.get 2 = sp
  requested : s.regs.get 9 = BitVec.ofNat 64 req
  current : s.regs.get 18 = BitVec.ofNat 64 k
  cursor : s.regs.get 20 = Unused.cursor a
  unused : s.regs.get 21 = -1

structure Ready (b : BootConfig) (s : State) (a sp : PAddr) (req k : Nat) (model : Model) : Prop
    extends Registers s a sp req k, Data b s.mem a req k model where
  layout : Layout sp
  smaller : req < k
  set : s.regs.get 10 = Buddy.set
  offset : s.regs.get 17 = BitVec.ofNat 64 k <<< 5
  address : s.regs.get 19 + s.regs.get 11 = a

structure Active (s : State) (a sp : PAddr) (req k : Nat) : Prop
    extends Registers s a sp req k where
  address : s.regs.get 19 = a
  list : s.regs.get 22 = Buddy.buddyVA k + (-32)
  page : s.regs.get 23 = 4096
  table : s.regs.get 24 = Enlist.table
  ref : s.regs.get 25 = -2
  counter : s.regs.get 26 = ListId.address
  bound : s.regs.get 8 = ListId.bound

structure Loop (b : BootConfig) (s : State) (a sp : PAddr) (req k : Nat) (model : Model) : Prop
    extends Active s a sp req k, Data b s.mem a req k model where
  layout : Layout sp
  saved : Word s.mem (spill sp) 8 Buddy.set

def Keeps (s t : State) := ∀ i : BitVec 5,
  i ∉ [1,8,10,11,12,13,14,15,18,19,22,23,24,25,26,27] → t.regs.get i = s.regs.get i

structure Effect (b : BootConfig) (a sp : PAddr) (req k : Nat) (m n : Memory) : Prop
    extends Shape m n where
  keep : ∀ {q len x}, Word m q len x → apart (spill sp) 24 q len →
    apart (Slot.pa b a 2) 8 q len → apart ListId.counter 8 q len →
    (∀ i, req ≤ i → i < k → apart (PushFront.slot i) 32 q len) →
    (∀ i, req ≤ i → i < k → apart (Slot.pa b (right a i) 0) 64 q len) →
    Word n q len x

structure Post (b : BootConfig) (s t : State) (a sp : PAddr) (req k : Nat) (model : Model) : Prop
    extends Loop b t a sp req req (distribute a req k model) where
  keeps : Keeps s t
  effect : Effect b a sp req k s.mem t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a sp : PAddr) (req k : Nat)
    (model : Model) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a sp req k model⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Split
