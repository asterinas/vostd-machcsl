import M0.Runtime.Kspace.Pool.Success.Code
import M0.Runtime.Kspace.Pool.Balance.Code
import M0.Runtime.Kspace.Pool.Return.Spec
import M0.Runtime.Kspace.Pool.Transfer.Code
import M0.Runtime.Kspace.Pool.Transfer.Pools.Code
import M0.Runtime.Kspace.Cache.Complete.Spec

/-! Count shared instructions once. The descriptor lookup comes from
insert_chunk. Both outcomes share a restore block and the balance call. -/
namespace M0.Runtime.Kspace.Pool
open MachCSL M0.Early

def splitExtra := code Split.setup ++ (Split.beforeLookup ++ code Split.resume ++
  Split.claimRows ++ Split.idRows ++ Split.linkRows)
def successExtra := splitExtra ++ Finish.rows ++ code GlobalReturn.successTag
def reserve := successExtra ++ Balance.rows ++ (Release.rows ++ Return.rows) ++ Transfer.rows ++
  code Transfer.Global.zero ++ LocalInsert.localRows ++ Cache.Complete.extra

end M0.Runtime.Kspace.Pool
