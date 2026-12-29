import M0.Code.AllocatorImage
import M0.Runtime.Kspace.Next.Code

/-! Borrow the one-page cache and call the pool allocator to refill
it on a miss. The busy-cache and nonempty-cache paths diverge. -/
namespace M0.Runtime.Kspace.Cache.Enter
open MachCSL M0.Early

def entry := Next.exitPC
def countPC := entry+0x86
def refillPC := entry+0x1a2
def returnPC := refillPC+14
def exitPC := KA.poolAlloc

def borrow := rv_sites% KA.allocatorSnapshot [entry,entry+30]
def count := rv_sites% KA.allocatorSnapshot [countPC,countPC+8]
def refill := rv_sites% KA.allocatorSnapshot [refillPC,returnPC]
def sites := borrow ++ count ++ refill
def rows := code sites

theorem size : rows.length = 16 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Cache.Enter
