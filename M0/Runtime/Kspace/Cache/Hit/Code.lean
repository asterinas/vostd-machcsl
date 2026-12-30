import M0.Code.PoolHitImage
import M0.Runtime.Kspace.Cache.Batch.Code
import M0.Runtime.Kspace.Cache.Debit.Spec
import M0.Runtime.Kspace.Cache.Restore.Spec

/-! The nonempty single-page cache bypasses the pool call and joins
the refill path at the common release of the borrow. -/
namespace M0.Runtime.Kspace.Cache.Hit
open MachCSL M0.Early

def entry := Enter.entry
def popPC := rv_pc% KA.frameAlloc [74]
def boundsPC := rv_pc% KA.frameAlloc [239]
def exitPC := Restore.exitPC

def take := rv_sites% KA.poolHitSnapshot [popPC,rv_pc% KA.frameAlloc [82]]
def claim := Enter.borrow ++ Enter.count
def sites := claim ++ take ++ Batch.success
def rows := code sites ++ Debit.rows ++ Restore.rows
def extra := code take

theorem size : extra.length = 8 ∧ (extra.map Prod.fst).Nodup := by decide +kernel
theorem count : sites.length = 25 := by decide +kernel

end M0.Runtime.Kspace.Cache.Hit
