import M0.Runtime.Kspace.Pool.Code

/-! The size calculation reaches the zero-alignment-order branch.
The size wins the comparison and is below the local allocator limit. -/
namespace M0.Runtime.Kspace.Pool.Order
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def entry := rv_pc% KA.poolAlloc [29]
def comparePC := rv_pc% KA.poolAlloc [116]
def localPC := rv_pc% KA.poolAlloc [120]
def returnPC := rv_pc% KA.poolAlloc [129]
def exitPC := KA.localAllocChunk

def count := rv_sites% KA.poolSnapshot [entry,rv_pc% KA.poolAlloc [75]]
def compareOrders := rv_sites% KA.poolSnapshot [comparePC,rv_pc% KA.poolAlloc [119]]
def call := rv_sites% KA.poolSnapshot [localPC,returnPC]
def sites := count ++ compareOrders ++ call
def rows := code sites

theorem size : rows.length = 58 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Order
