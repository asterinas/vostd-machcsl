import M0.Code.PoolCacheImage
import M0.Runtime.Kspace.Cache.Enter.Code

/-! Both branches drop the cache borrow. The failure branch skips
the per-CPU accounting call. -/
namespace M0.Runtime.Kspace.Cache.Batch
open MachCSL M0.Early

def entry := Enter.returnPC
def fillPC := rv_pc% KA.frameAlloc [178]
def firstPC := rv_pc% KA.frameAlloc [186]
def morePC := rv_pc% KA.frameAlloc [190]
def secondPC := rv_pc% KA.frameAlloc [195]
def sizePC := rv_pc% KA.frameAlloc [198]
def hitPC := rv_pc% KA.frameAlloc [127]
def missPC := rv_pc% KA.frameAlloc [219]
def chargePC := rv_pc% KA.frameAlloc [133]
def checkPC := rv_pc% KA.frameAlloc [161]
def exitPC (hit : Bool) := if hit then chargePC else checkPC

def test := rv_sites% KA.poolCacheSnapshot [entry,fillPC]
def fill := rv_sites% KA.poolCacheSnapshot [fillPC,firstPC]
def first := rv_sites% KA.poolCacheSnapshot [firstPC,morePC]
def more := rv_sites% KA.poolCacheSnapshot [morePC,secondPC]
def second := rv_sites% KA.poolCacheSnapshot [secondPC,sizePC]
def size := rv_sites% KA.poolCacheSnapshot [sizePC,rv_pc% KA.frameAlloc [201]]
def success := rv_sites% KA.poolCacheSnapshot [hitPC,chargePC]
def failure := rv_sites% KA.poolCacheSnapshot [missPC,rv_pc% KA.frameAlloc [224]]
def write := fill ++ first ++ more ++ second ++ size
def sites := test ++ (write ++ success) ++ failure
def rows := code sites

theorem length : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Cache.Batch
