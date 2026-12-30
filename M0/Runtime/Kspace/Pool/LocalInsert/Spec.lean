import M0.Runtime.Kspace.Pool.LocalInsert.Code

/-! Insert a detached block without coalescing. The already-filled
case is admitted, including every order-17 push. At smaller orders
the XOR buddy may belong to any list except this local bucket. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Insertion
open FrameAllocator.Lists (Model)
open Report (Word)

structure Ready (b : BootConfig) (s : State) (base sp lo : PAddr) (k : Nat)
    (g l : Model) : Prop where
  ptr : s.regs.get 2 + (-192) = sp
  set : s.regs.get 10 = base
  addr : s.regs.get 11 = lo
  order : s.regs.get 12 = BitVec.ofNat 64 k
  small : k < 18
  aligned : lo.toNat % Buddy.chunkBytes k = 0
  frame : Slot.Frame b lo
  released : Released b s.mem lo
  stored : Local.Stored b s.mem base g l
  pub : Track.Published (Track.region b) s.mem
  space : Walk.StackSpace s.mem
  stack : Insertion.Stack sp
  table : Table base 18
  separate : apart (physical base) (Insertion.bytes 18) buddyListsPA buddyListBytes
  track : apart (physical base) (Insertion.bytes 18) trackingPA 16
  away : k ≠ 17 → Buddy.buddyAddr lo k ∉ l.heads k
  room : l.tag k = 0 → l.source.toNat < 2^63-1

def Keeps (s t : State) : Prop :=
  ∀ i ∈ ([1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] : List (BitVec 5)), t.regs.get i = s.regs.get i

structure Effect (b : BootConfig) (m n : Memory) (base sp lo : PAddr) (k : Nat)
    (xs : List PAddr) : Prop extends Shape m n where
  keep : ∀ {q len x}, Word m q len x → apart (first sp) 104 q len →
    apart (physical (dst sp)) 16 q len → apart ListId.counter 8 q len →
    apart (header base k) 32 q len → apart (totalPA base 18) 8 q len →
    apart (Slot.pa b lo 0) 64 q len →
    (∀ a, xs.head? = some a → apart (Slot.pa b a 1) 8 q len) → Word n q len x

structure Post (b : BootConfig) (s t : State) (base sp lo : PAddr) (k : Nat)
    (g l : Model) : Prop where
  keeps : Keeps s t
  pub : Track.Published (Track.region b) t.mem
  space : Walk.StackSpace t.mem
  stored : Local.Stored b t.mem base (Local.advance g l k) (Local.credit l lo k)
  effect : Effect b s.mem t.mem base sp lo k (l.heads k)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (base sp lo : PAddr) (k : Nat)
    (g l : Model) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t base sp lo k g l⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.LocalInsert
