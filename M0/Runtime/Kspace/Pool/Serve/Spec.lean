import M0.Runtime.Kspace.Pool.Success.Coverage
import M0.Runtime.FrameAllocator.Insertion.Stack

/-! Both results of the global search reach the same balancing call.
A successful request removes exactly one requested interval, even
when the first nonempty list was at a strictly larger order. -/
namespace M0.Runtime.Kspace.Pool.Serve
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model Block)
open GlobalSearch (selected)
open Report (Word)

def block (m : Model) (req : Nat) := (m.heads (selected m req)).headD (0 : PAddr)
def granted (m : Model) (req : Nat) := selected m req < 32
instance (m : Model) (req : Nat) : Decidable (granted m req) := inferInstanceAs (Decidable (selected m req < 32))

def current (m : Model) (req : Nat) :=
  if granted m req then Success.result m req (selected m req) (block m req) else m
def amount (m : Model) (req : Nat) :=
  if granted m req then m.amount - Buddy.size req else m.amount
def consumed (m : Model) (req : Nat) :=
  if granted m req then Buddy.chunkBytes req else 0
def allocated (m : Model) (req pos : Nat) :=
  granted m req ∧ (Block.mk (block m req) req).contains pos

structure Ready (b : BootConfig) (m : Model) (req : Nat) (s : State) (r : RegMap)
    (u : State) : Prop where
  choice : Choose.Ready b m req s r
  stack : r.get 2 = Pool.stack
  pick : Choose.Post b m req s r u
  hit : granted m req → Success.Ready b m req (selected m req) (block m req) s r u

structure Post (b : BootConfig) (m : Model) (req : Nat) (s : State) (r : RegMap) (t : State) : Prop where
  tag : t.regs.get 19 = if granted m req then 1 else 0
  addr : granted m req → t.regs.get 20 = block m req
  released : granted m req → Insertion.Released b t.mem (block m req)
  interior : granted m req → Split.Interior b t.mem (block m req) req
  sp : t.regs.get 2 = Pool.stack
  gp : t.regs.get 3 = s.regs.get 3
  lists : t.regs.get 10 = r.get 18
  guard : t.regs.get 11 = Pool.stack
  ra : t.regs.get 1 = BalanceCall.returnPC
  regs : ∀ i ∈ [2,8,9,18,21,22,23,24,25,26,27], t.regs.get i = r.get i
  shape : Shape s.mem t.mem
  keep : ∀ {q n x}, Word s.mem q n x → Success.Outside q n → Word t.mem q n x
  stored : Stock.Stored b t.mem (current m req)
  total : Word t.mem Buddy.totalPA 8 (amount m req)
  bytes : (amount m req).toNat + consumed m req = m.amount.toNat
  inventory : Success.Exclusive m → Success.Inventory b s.mem m →
    Success.Inventory b t.mem (current m req)
  coverage : Success.Exclusive m → Success.Exclusive (current m req) ∧
    (∀ pos, allocated m req pos → Success.Covered m pos) ∧
    ∀ pos, Success.Covered (current m req) pos ↔ Success.Covered m pos ∧ ¬ allocated m req pos

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (m : Model) (req : Nat) (s : State) (r : RegMap)
    (u : State) : Binary.Contract GF where
  entry := Choose.exitPC m req
  exitPC := BalanceCall.exitPC
  code := Success.rows
  pre := u.own cpu
  post := iprop% ∃ t : State, ⌜Post b m req s r t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Serve
