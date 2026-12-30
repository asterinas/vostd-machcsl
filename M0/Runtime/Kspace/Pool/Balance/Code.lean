import M0.Code.PoolBalanceImage
import M0.Code.PoolReturnImage
import M0.Runtime.Early.EarlyDecode

/-! The two directions of balance use the same order calculation.
The lock is already held, so the reacquisition loops are out of scope. -/
namespace M0.Runtime.Kspace.Pool.Balance
open MachCSL M0.Bare M0.Early

def entry := KA.poolBalance
def guardPC := rv_pc% KA.poolBalance [6]
def divPC := rv_pc% KA.poolBalance [11]
def testPC := rv_pc% KA.poolBalance [12]
def lowPC := rv_pc% KA.poolBalance [16]
def highPC := rv_pc% KA.poolBalance [92]
def retPC := rv_pc% KA.poolBalance [165]

def tag := rv_sites% KA.poolBalanceSnapshot [entry,rv_pc% KA.poolBalance [3]]
def guard := rv_sites% KA.poolBalanceSnapshot [guardPC,divPC]
def start := tag ++ guard
def divide := rv_row% KA.poolBalanceSnapshot [divPC]
def test := rv_sites% KA.poolBalanceSnapshot [testPC,lowPC]
def low := rv_sites% KA.poolBalanceSnapshot [lowPC,rv_pc% KA.poolBalance [18]]
def high := rv_sites% KA.poolBalanceSnapshot [highPC,rv_pc% KA.poolBalance [93]]
def ret := rv_sites% KA.poolBalanceSnapshot [retPC,rv_pc% KA.poolBalance [166]]

/-- True moves blocks out of the global pool and into this CPU's pool. -/
def beginPC (inward : Bool) := if inward then rv_pc% KA.poolBalance [18] else rv_pc% KA.poolBalance [93]
def countPC (inward : Bool) := if inward then rv_pc% KA.poolBalance [23] else rv_pc% KA.poolBalance [98]
def zeroPC (inward : Bool) := if inward then rv_pc% KA.poolBalance [176] else rv_pc% KA.poolBalance [166]
def callPC (inward : Bool) := if inward then rv_pc% KA.poolBalance [182] else rv_pc% KA.poolBalance [172]
def transferPC (inward : Bool) := if inward then KA.balanceToLocal else KA.balanceToGlobal

def beginMove (inward : Bool) := if inward then
    rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [18],rv_pc% KA.poolBalance [23]]
  else rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [93],rv_pc% KA.poolBalance [98]]
def count (inward : Bool) := if inward then
    rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [23],rv_pc% KA.poolBalance [69]]
  else rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [98],rv_pc% KA.poolBalance [144]]
def zero (inward : Bool) := if inward then
    rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [176],rv_pc% KA.poolBalance [182]]
  else rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [166],rv_pc% KA.poolBalance [172]]
def call (inward : Bool) := if inward then
    rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [182],rv_pc% KA.poolBalance [188]]
  else rv_sites% KA.poolBalanceSnapshot [rv_pc% KA.poolBalance [172],rv_pc% KA.poolBalance [176]]

def direction (inward : Bool) := beginMove inward ++ (count inward ++ zero inward) ++ call inward
def after := test ++ (low ++ high) ++ (ret ++ (direction true ++ direction false))
def rows := code start ++ [(divPC,divide)] ++ code after

theorem size : rows.length = 141 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Balance
