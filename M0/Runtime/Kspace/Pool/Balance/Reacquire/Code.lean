import M0.Runtime.Kspace.Pool.Balance.Unlocked.Code
import M0.Runtime.Kspace.Pool.Balance.Count

/-! Reacquisition with interrupts disabled and an uncontended lock.
Both balance directions have the same register-independent effect. -/
namespace M0.Runtime.Kspace.Pool.Balance.Reacquire
open MachCSL M0.Bare M0.Early

def setupPC (d : Bool) := if d then
  rv_pc% KA.poolBalance [74]
else
  rv_pc% KA.poolBalance [149]
def amoPC (d : Bool) := if d then
  rv_pc% KA.poolBalance [77]
else
  rv_pc% KA.poolBalance [152]
def testPC (d : Bool) := if d then
  rv_pc% KA.poolBalance [78]
else
  rv_pc% KA.poolBalance [153]
def storePC (d : Bool) := if d then
  rv_pc% KA.poolBalance [84]
else
  rv_pc% KA.poolBalance [159]

def status (d : Bool) : Switch.Code := if d then
  [(rv_pc% KA.poolBalance [69],rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [69]]),
   (rv_pc% KA.poolBalance [70],rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [70]]),
   (rv_pc% KA.poolBalance [71],rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [71]])]
else
  [(rv_pc% KA.poolBalance [144],rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [144]]),
   (rv_pc% KA.poolBalance [145],rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [145]]),
   (rv_pc% KA.poolBalance [146],rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [146]])]

def setup (d : Bool) := if d then
  rv_sites% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [74],rv_pc% KA.poolBalance [77]]
else
  rv_sites% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [149],rv_pc% KA.poolBalance [152]]

def amo (d : Bool) := if d then
  rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [77]]
else
  rv_row% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [152]]

def test (d : Bool) := if d then
  rv_sites% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [78],rv_pc% KA.poolBalance [80]]
else
  rv_sites% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [153],rv_pc% KA.poolBalance [155]]

def store (d : Bool) := if d then
  rv_sites% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [84],rv_pc% KA.poolBalance [92]]
else
  rv_sites% KA.poolBalanceLocalSnapshot [rv_pc% KA.poolBalance [159],rv_pc% KA.poolBalance [165]]

def rows (d : Bool) :=
  status d ++ code (setup d) ++ [(amoPC d,amo d)] ++ code (test d) ++ code (store d)

def extra := rows true ++ rows false

theorem size : extra.length = 32 ∧ ((extra ++ Unlocked.extra ++ Balance.rows).map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Kspace.Pool.Balance.Reacquire
