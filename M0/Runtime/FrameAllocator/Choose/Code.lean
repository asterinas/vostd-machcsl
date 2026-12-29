import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Split.Code

/-! One iteration's order calculation, including both the zero-address
case and the path which keeps the alignment order in a2. -/
namespace M0.Runtime.FrameAllocator.Choose
open MachCSL M0.Bare M0.Early

def entry := Split.loopPC
def hashPC := entry + 2
def zeroPC := entry + 0x1e
def spreadPC := entry + 0x22
def countPC := entry + 0x4a
def orderPC := entry + 0x74
def branchPC := entry + 0x84
def movePC := entry + 0x88
def exitPC := entry + 0x8a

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
