import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.Kspace.Next.Code

/-! Borrow the one-page cache and call the pool allocator to refill
it on a miss. The busy-cache and nonempty-cache paths diverge. -/
namespace M0.Runtime.Kspace.Cache.Enter
open MachCSL M0.Early

def entry := Next.exitPC
def countPC := rv_next% entry [44]
def refillPC := rv_next% entry [143]
def returnPC := rv_next% refillPC [5]
def exitPC := KA.poolAlloc

def borrow := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [9]]
def count := rv_sites% KA.allocatorSnapshot [countPC,rv_next% countPC [2]]
def refill := rv_sites% KA.allocatorSnapshot [refillPC,returnPC]
def sites := borrow ++ count ++ refill
def rows := code sites

theorem size : rows.length = 16 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Cache.Enter
