import M0.Runtime.Kspace.Pool.LocalTake.Debit
import M0.Runtime.Kspace.Pool.LocalReturn.Spec
import M0.Runtime.Kspace.Pool.Success.Fields
import M0.Runtime.Kspace.Pool.Local.Boot

/-! The nonempty continuation of a local allocation. The selected
head, saved caller, table, remaining blocks and requested order are
all explicit parameters. Only the two ELF entry points fix capacity. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model)
open Report (Word)

abbrev pending (l : Model) (req k : Nat) (a : PAddr) :=
  Split.distribute a req k (Stock.pop l k)

abbrev result := Success.result

def globalAfter (g l : Model) (req k : Nat) (a : PAddr) :=
  {g with source := (result l req k a).source}

def Outside (base : PAddr) (d : Nat) (q : PAddr) (len : Nat) :=
  apart (Finish.Drop.base (Stack.addr d)) 40 q len ∧
  apart (Split.spill (Stack.addr d)) 24 q len ∧
  apart ListId.counter 8 q len ∧ apart (physical base) (Insertion.bytes 18) q len ∧
  q.toNat + len ≤ Input.Tail.apPA.toNat

structure Effect (base : PAddr) (d : Nat) (m n : Memory) : Prop extends Shape m n where
  keep : ∀ {q len v}, Word m q len v → Outside base d q len → Word n q len v

structure Separate (base : PAddr) : Prop where
  shared : apart (physical base) (Insertion.bytes 18) buddyListsPA buddyListBytes
  track : apart (physical base) (Insertion.bytes 18) trackingPA 16
  destructor : apart (physical base) (Insertion.bytes 18) (physical Enlist.table) 8
  callback : apart (physical base) (Insertion.bytes 18) (physical (Enlist.table+32)) 8

theorem primary : Separate Local.primary := by constructor <;> decide +kernel

structure Ready (b : BootConfig) (s : State) (r : RegMap) (d req k : Nat) (a : PAddr)
    (xs : List PAddr) (base : PAddr) (g l : Model) : Prop where
  detach : Detach.Ready b s req k a xs (l.tag k) base 18
  saved : LocalReturn.Ready s r
  stack : r.get 2 + Miss.frameShift = Stack.addr d
  aligned : d % 8 = 0
  below : d + 192 ≤ initStackSize
  enough : 48 ≤ d
  space : Walk.StackSpace s.mem
  held : Local.Stored b s.mem base g l
  separate : Separate base
  head : l.heads k = a :: xs
  skipped : ∀ j, req ≤ j → j < k → l.heads j = []
  interior : Split.Interior b s.mem a k
  pub : Track.Published (Track.region b) s.mem
  dispatch : Finish.Dispatch s.mem
  room : l.source.toNat + (k - req) ≤ 2^63 - 1

abbrev PreservesOutside := Success.PreservesOutside

structure Post (b : BootConfig) (s t : State) (r : RegMap) (d req k : Nat) (a base : PAddr)
    (g l : Model) : Prop where
  tag : t.regs.get 10 = 1
  payload : t.regs.get 11 = a
  gp : t.regs.get 3 = s.regs.get 3
  regs : ∀ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get i = r.get i
  effect : Effect base d s.mem t.mem
  stored : Local.Stored b t.mem base (globalAfter g l req k a) (result l req k a)
  interior : Split.Interior b t.mem a req
  unused : Word t.mem (Slot.pa b a 5) 8 (-1)
  unlinked : Word t.mem (Slot.pa b a 7) 8 0
  copy : Success.Preserves b l (result l req k a) s.mem t.mem
  outside : PreservesOutside b l s.mem t.mem

def entry := Detach.Target.hart.entry
def exactRows := Finish.At.rows .hart ++ LocalReturn.rows true
def afterRows := Divide.rows .hart ++ exactRows
def rows := Detach.Target.hart.rows ++ afterRows

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (r : RegMap) (d req k : Nat)
    (a base : PAddr) (g l : Model) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (r.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t r d req k a base g l⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.LocalTake
