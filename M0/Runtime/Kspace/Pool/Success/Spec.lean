import M0.Runtime.Kspace.Pool.Success.Code
import M0.Runtime.Kspace.Pool.Choose.Spec
import M0.Runtime.Kspace.Pool.Split.Spec
import M0.Runtime.Kspace.Pool.Finish.Spec

/-! A nonempty search result names the removed block, the original
order and the actual caller register file. Only the initialization
adapter needs to know how the initial lists were populated. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open FrameAllocator.Lists (Model)

def result (m : Model) (req k : Nat) (a : PAddr) :=
  Stock.debit (Split.distribute a req k (Stock.pop m k)) req

abbrev OutsideAt (sp q : PAddr) (n : Nat) :=
  apart (Finish.Drop.base sp) 40 q n ∧
  apart (Split.spill sp) 24 q n ∧ apart ListId.counter 8 q n ∧
  apart buddyListsPA buddyListBytes q n ∧ q.toNat + n ≤ Input.Tail.apPA.toNat

abbrev Outside := OutsideAt Miss.stack

def Inventory (b : BootConfig) (mem : Memory) (m : Model) :=
  ∀ j, j < 32 → ∀ a ∈ m.heads j, Split.Interior b mem a j

def Unlisted (m : Model) (a : PAddr) := ∀ j, j < 32 → a ∉ m.heads j

def Preserves (b : BootConfig) (m n : Model) (s t : Memory) :=
  ∀ {y}, Slot.Frame b y → Unlisted m y →
    ((∃ tag, tag ≠ 0 ∧ Word s (Slot.pa b y 7) 8 tag) ∨ Unlisted n y) →
    Lists.Copy b s t y

structure Ready (b : BootConfig) (m : Model) (req k : Nat) (a : PAddr)
    (s : State) (r : RegMap) (u : State) : Prop where
  choice : Choose.Ready b m req s r
  stack : r.get 2 = Pool.stack
  framed : Framed s.mem
  pub : Track.Published (Track.region b) s.mem
  dispatch : Finish.Dispatch s.mem
  index : k = GlobalSearch.selected m req
  small : k < 32
  interior : Split.Interior b s.mem a k
  budget : Buddy.chunkBytes req ≤ m.amount.toNat
  detached : ∃ xs, m.heads k = a :: xs ∧ Remove.Post b s u req k a xs (m.tag k)

structure Post (b : BootConfig) (m : Model) (req k : Nat) (a : PAddr)
    (s : State) (r : RegMap) (t : State) : Prop where
  tag : t.regs.get 19 = 1
  addr : t.regs.get 20 = a
  sp : t.regs.get 2 = Pool.stack
  gp : t.regs.get 3 = s.regs.get 3
  lists : t.regs.get 10 = r.get 18
  guard : t.regs.get 11 = Pool.stack
  ra : t.regs.get 1 = BalanceCall.returnPC
  regs : ∀ i ∈ [2,8,9,18,21,22,23,24,25,26,27], t.regs.get i = r.get i
  shape : Shape s.mem t.mem
  keep : ∀ {q n x}, Word s.mem q n x → Outside q n → Word t.mem q n x
  stored : Stock.Stored b t.mem (result m req k a)
  amount : Word t.mem Buddy.totalPA 8 (m.amount - Buddy.size req)
  bytes : (result m req k a).amount.toNat + Buddy.chunkBytes req = m.amount.toNat
  interior : Split.Interior b t.mem a req
  unused : Word t.mem (Slot.pa b a 5) 8 (-1)
  unlinked : Word t.mem (Slot.pa b a 7) 8 0
  copy : Preserves b m (result m req k a) s.mem t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (m : Model) (req k : Nat) (a : PAddr)
    (s : State) (r : RegMap) (u : State) : Binary.Contract GF where
  entry := entry req k
  exitPC := exitPC
  code := rows
  pre := u.own cpu
  post := iprop% ∃ t : State, ⌜Post b m req k a s r t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Success
