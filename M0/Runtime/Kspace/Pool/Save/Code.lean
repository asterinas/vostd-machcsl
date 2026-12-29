import M0.Runtime.Kspace.Pool.Code

/-! The pool prologue ends immediately before the load of the local
pool's borrow flag. The two interleaved AUIPC pairs are part of it. -/
namespace M0.Runtime.Kspace.Pool.Save
open MachCSL M0.Early

def entry := KA.poolAlloc
def storePC := rv_pc% KA.poolAlloc [1]
def locatePC := rv_pc% KA.poolAlloc [9]
def exitPC := rv_pc% KA.poolAlloc [17]

def save := rv_sites% KA.poolSnapshot [entry,locatePC]
def locate := rv_sites% KA.poolSnapshot [locatePC,exitPC]
def sites := save ++ locate
def rows := code sites

theorem size : rows.length = 17 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Save
