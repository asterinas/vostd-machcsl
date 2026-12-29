import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Choose.Code

/-! A fresh iteration checks SIE and takes the pool lock. Later
chunks skip the AMO while the lock remains held. -/
namespace M0.Runtime.FrameAllocator.Lock
open MachCSL M0.Bare M0.Early

def entry := Choose.exitPC
def csrPC := rv_next% entry [3]
def amoPC := rv_next% entry [10]
def testPC := rv_next% entry [11]
def flagPC := rv_next% Add.entry [78]
def exitPC := rv_next% flagPC [1]

def check := rv_sites% KA.allocatorSnapshot [entry,csrPC]
def csrRows : Switch.Code :=
  [(csrPC,rv_row% KA.allocatorSnapshot [csrPC]),(rv_next% csrPC [1],rv_row% KA.allocatorSnapshot [rv_next% csrPC [1]]),
   ((rv_next% csrPC [2]),rv_row% KA.allocatorSnapshot [rv_next% csrPC [2]])]
def amo := rv_row% KA.allocatorSnapshot [amoPC]
def test := rv_sites% KA.allocatorSnapshot [testPC,rv_next% entry [14]]
def flag := rv_sites% KA.allocatorSnapshot [flagPC,exitPC]
def after := test ++ flag
def rows := code check ++ csrRows ++ [(amoPC,amo)] ++ code after

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Lock
