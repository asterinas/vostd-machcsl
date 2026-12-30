import M0.Code.PoolLocalSuccessImage
import M0.Runtime.Kspace.Pool.BalanceCall.Spec
import M0.Runtime.Kspace.Pool.Miss.Return.Code

/-! The successful local path skips the global lock. Its size check
uses the same shift and mask as the global path, with the opposite
branch sense. The jump at 144 skips the release of an unheld lock. -/
namespace M0.Runtime.Kspace.Pool.LocalBalance
open MachCSL M0.Early Metadata Iris

def entry := rv_pc% KA.poolAlloc [131]
def shiftPC := rv_pc% KA.poolAlloc [133]
def testPC := rv_pc% KA.poolAlloc [134]
def bypassPC := rv_pc% KA.poolAlloc [144]
def save := rv_sites% KA.poolLocalSuccessSnapshot [entry,shiftPC]
def shift := rv_row% KA.poolLocalSuccessSnapshot [shiftPC]
def test := rv_sites% KA.poolLocalSuccessSnapshot [testPC,BalanceCall.passPC]
def bypass := rv_sites% KA.poolLocalSuccessSnapshot [bypassPC,Miss.Return.exitPC]
def checkRows := code save ++ [(shiftPC,shift)] ++ code test
def extra := checkRows ++ code bypass
def rows := checkRows ++ code BalanceCall.pass

structure Args (s : State) (req : Nat) : Prop extends BalanceCall.Args s true req where
  one : s.regs.get 19 = 1

structure Ready (s : State) (req : Nat) : Prop where
  args : Args s req
  bytes : s.regs.get 8 = FrameAllocator.Buddy.size req

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := entry
  exitPC := BalanceCall.exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜BalanceCall.Post s t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.LocalBalance
