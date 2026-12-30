import M0.Code.PoolGlobalImage
import M0.Runtime.Kspace.Pool.Miss.Frame.Code

/-! The guard records the lock address and whether interrupts need
restoring. The nonzero-order call skips the order-zero fast path. -/
namespace M0.Runtime.Kspace.Pool.GlobalCall
open MachCSL M0.Early

def entry := rv_pc% KA.poolAlloc [159]
def returnPC := rv_pc% KA.poolAlloc [166]
def callee := KA.globalAllocChunk
def copyPC := rv_pc% KA.globalAllocChunk [14]
def exitPC := rv_pc% KA.globalAllocChunk [141]

def invoke := rv_sites% KA.poolGlobalSnapshot [entry,returnPC]
def prologue := rv_sites% KA.poolGlobalSnapshot [callee,copyPC]
def check := rv_sites% KA.poolGlobalSnapshot [copyPC,rv_pc% KA.globalAllocChunk [16]]
def sites := invoke ++ (prologue ++ check)
def rows := code sites

theorem size : rows.length = 23 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.GlobalCall
