import M0.Code.PoolBalanceLocalImage
import M0.Runtime.Kspace.Pool.Balance.Code
import M0.Runtime.Kspace.Pool.LocalBalance.Spec
import M0.Runtime.Kspace.Pool.Release.Spec

/-! A tag of two means the global lock was not taken. The size
is sampled from the published word until a transfer is needed. -/
namespace M0.Runtime.Kspace.Pool.Balance.Unlocked
open MachCSL M0.Bare M0.Early

def samplePC := rv_pc% KA.poolBalance [3]
def countStartPC := rv_pc% KA.poolBalance [8]
def sample := rv_sites% KA.poolBalanceLocalSnapshot [samplePC,guardPC]
def cpuCount := rv_sites% KA.poolBalanceSnapshot [countStartPC,divPC]
def loadSites := tag ++ sample ++ cpuCount
def afterSites := test ++ (low ++ high) ++ ret
def bypass := Release.test ++ LocalBalance.bypass
def rows := code loadSites ++ [(divPC,divide)] ++ code afterSites
def returnRows := rows ++ code bypass
def extra := code sample

theorem size : extra.length = 3 ∧ ((extra ++ Balance.rows).map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Kspace.Pool.Balance.Unlocked
