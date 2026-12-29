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

def window : Binary.Snapshot :=
  [⟨entry.toNat,140,0xf513862a00a6636303f6c5138e6900ba8613038656939556032606330196763396360046569396360186f6b301867633002656938e150176f6b300165693fff646138e55020656938e55010656938e55008656938e55004656938e55002656938e5500d4569300c4561304000513a0190005450395325156061391690002761703b505338d6d40b00533cd99⟩]

def check := rv_sites% window [entry,hashPC]
def hash := rv_sites% window [hashPC,zeroPC]
def zero := rv_sites% window [zeroPC,spreadPC]
def spread := rv_sites% window [spreadPC,countPC]
def count := rv_sites% window [countPC,orderPC]
def orders := rv_sites% window [orderPC,branchPC]
def test := rv_sites% window [branchPC,movePC]
def move := rv_sites% window [movePC,exitPC]
def address := check ++ (hash ++ zero)
def sites := address ++ spread ++ count ++ orders ++ (test ++ move)
def rows := code sites

theorem size : rows.length = 43 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Choose
