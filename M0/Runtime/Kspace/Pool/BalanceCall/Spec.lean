import M0.Code.PoolReturnImage
import M0.Runtime.Kspace.Pool.GlobalCall.Code
import M0.Runtime.FrameAllocator.Buddy.Shift
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! The caller tests whether an allocation yielded an oversized block.
All failures and whole-block successes skip the tail deallocation and
enter the same balancing call, with the guard still on the stack. -/
namespace M0.Runtime.Kspace.Pool.BalanceCall
open MachCSL M0.Early Metadata FrameAllocator Iris

def entry := GlobalCall.returnPC
def shiftPC := rv_pc% KA.poolAlloc [169]
def testPC := rv_pc% KA.poolAlloc [170]
def tailPC := rv_pc% KA.poolAlloc [173]
def passPC := rv_pc% KA.poolAlloc [137]
def returnPC := rv_pc% KA.poolAlloc [141]
def exitPC := KA.poolBalance

def save := rv_sites% KA.poolReturnSnapshot [entry,shiftPC]
def shift := rv_row% KA.poolReturnSnapshot [shiftPC]
def test := rv_sites% KA.poolReturnSnapshot [testPC,tailPC]
def pass := rv_sites% KA.poolReturnSnapshot [passPC,returnPC]
def checkRows := code save ++ [(shiftPC,shift)] ++ code test
def rows := checkRows ++ code pass

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

structure Args (s : State) (success : Bool) (req : Nat) : Prop where
  small : req < 32
  order : s.regs.get 9 = BitVec.ofNat 64 req
  tag : s.regs.get 10 = if success then 1 else 0

structure Ready (s : State) (success : Bool) (req : Nat) : Prop extends Args s success req where
  bytes : s.regs.get 8 = Buddy.size req

def splitTag (s : State) (success : Bool) (req : Nat) :=
  success && (s.regs.get 8).ult (Buddy.size req)

def nextPC (s : State) (success : Bool) (req : Nat) :=
  if splitTag s success req then tailPC else passPC

structure Post (s t : State) : Prop where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,19,20] → t.regs.get k = s.regs.get k
  tag : t.regs.get 19 = s.regs.get 10
  addr : t.regs.get 20 = s.regs.get 11
  lists : t.regs.get 10 = s.regs.get 18
  guard : t.regs.get 11 = s.regs.get 2
  ra : t.regs.get 1 = returnPC

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.BalanceCall
