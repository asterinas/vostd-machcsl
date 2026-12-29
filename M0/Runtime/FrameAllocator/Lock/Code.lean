import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Choose.Code

/-! A fresh iteration checks SIE and takes the pool lock. Later
chunks skip the AMO while the lock remains held. -/
namespace M0.Runtime.FrameAllocator.Lock
open MachCSL M0.Bare M0.Early

def entry := Choose.exitPC
def csrPC := entry+10
def amoPC := entry+30
def testPC := entry+34
def flagPC := Add.entry+0xe8
def exitPC := flagPC+4

def check := rv_sites% KA.allocatorSnapshot [entry,csrPC]
def csrRows : Switch.Code :=
  [(csrPC,rv_row% KA.allocatorSnapshot [csrPC]),(csrPC+4,rv_row% KA.allocatorSnapshot [csrPC+4]),
   (csrPC+6,rv_row% KA.allocatorSnapshot [csrPC+6])]
def amo := rv_row% KA.allocatorSnapshot [amoPC]
def test := rv_sites% KA.allocatorSnapshot [testPC,entry+42]
def flag := rv_sites% KA.allocatorSnapshot [flagPC,exitPC]
def after := test ++ flag
def rows := code check ++ csrRows ++ [(amoPC,amo)] ++ code after

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Lock
