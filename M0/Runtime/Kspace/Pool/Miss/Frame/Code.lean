import M0.Runtime.Kspace.Pool.Miss.Code

/-! The nonzero order branch skips the order-zero allocation path. -/
namespace M0.Runtime.Kspace.Pool.Miss.Frame
open MachCSL M0.Early

def entry := KA.localAllocChunk
def copyPC := rv_pc% KA.localAllocChunk [14]
def exitPC := rv_pc% KA.localAllocChunk [141]

def prologue := rv_sites% KA.poolMissSnapshot [entry,copyPC]
def check := rv_sites% KA.poolMissSnapshot [copyPC,rv_pc% KA.localAllocChunk [16]]
def sites := prologue ++ check
def rows := code sites

theorem size : rows.length = 16 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Miss.Frame
