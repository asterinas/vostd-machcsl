import M0.Runtime.Kspace.Pool.Fallback.Spec
import M0.Runtime.Kspace.Pool.Remove.Spec
import M0.Runtime.Kspace.Pool.BalanceCall.Spec
import M0.Runtime.Kspace.Pool.GlobalReturn.Spec

/-! Branch on the search result without assuming the machine has an
eight-page block. A miss returns to the caller before balancing. A hit
detaches the selected head before any split or debit has occurred. -/
namespace M0.Runtime.Kspace.Pool.Choose
open MachCSL M0.Early Metadata FrameAllocator Iris
open GlobalSearch (selected)

def entry := GlobalSearch.exitPC
def exitPC (m : Lists.Model) (req : Nat) :=
  if selected m req < 32 then Remove.exitPC req (selected m req) else BalanceCall.exitPC

def emptyRows := GlobalReturn.rows false ++ BalanceCall.rows
def rows := Remove.rows ++ emptyRows

theorem size : rows.length = 59 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

/-- Saved caller state can be arbitrary, except for the requested
size and order. In particular no allocator-success flag is required. -/
structure Ready (b : BootConfig) (m : Lists.Model) (req : Nat) (s : State) (r : RegMap) : Prop where
  small : req < 32
  order : s.regs.get 9 = BitVec.ofNat 64 req
  set : s.regs.get 10 = Buddy.set
  chosen : selected m req < 32 → s.regs.get 18 = BitVec.ofNat 64 (selected m req)
  stored : Lists.Stored b s.mem m
  saved : GlobalReturn.Ready s r
  requested : r.get 9 = BitVec.ofNat 64 req
  bytes : r.get 8 = Buddy.size req

inductive Post (b : BootConfig) (m : Lists.Model) (req : Nat) (s : State) (r : RegMap) (t : State) : Prop
  | hit {a xs} (small : selected m req < 32) (head : m.heads (selected m req) = a :: xs)
      (step : Remove.Post b s t req (selected m req) a xs (m.tag (selected m req)))
  | empty {u} (none : selected m req = 32)
      (ret : GlobalReturn.Post false s r u) (call : BalanceCall.Post u t)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (m : Lists.Model) (req : Nat) (s : State) (r : RegMap) :
    Binary.Contract GF where
  entry := entry m req
  exitPC := exitPC m req
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b m req s r t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Choose
