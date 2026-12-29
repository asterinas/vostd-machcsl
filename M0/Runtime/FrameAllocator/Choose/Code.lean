import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Split.Code

/-! One iteration's order calculation, including both the zero-address
case and the path which keeps the alignment order in a2. -/
namespace M0.Runtime.FrameAllocator.Choose
open MachCSL M0.Bare M0.Early

def entry := Split.loopPC
def hashPC := rv_next% entry [1]
def zeroPC := rv_next% entry [10]
def spreadPC := rv_next% entry [11]
def countPC := rv_next% entry [24]
def orderPC := rv_next% entry [36]
def branchPC := rv_next% entry [41]
def movePC := rv_next% entry [42]
def exitPC := rv_next% entry [43]

def check := rv_sites% KA.allocatorSnapshot [entry,hashPC]
def hash := rv_sites% KA.allocatorSnapshot [hashPC,zeroPC]
def zero := rv_sites% KA.allocatorSnapshot [zeroPC,spreadPC]
def spread := rv_sites% KA.allocatorSnapshot [spreadPC,countPC]
def count := rv_sites% KA.allocatorSnapshot [countPC,orderPC]
def orders := rv_sites% KA.allocatorSnapshot [orderPC,branchPC]
def test := rv_sites% KA.allocatorSnapshot [branchPC,movePC]
def move := rv_sites% KA.allocatorSnapshot [movePC,exitPC]
def address := check ++ (hash ++ zero)
def sites := address ++ spread ++ count ++ orders ++ (test ++ move)
def rows := code sites

theorem size : rows.length = 43 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Choose
