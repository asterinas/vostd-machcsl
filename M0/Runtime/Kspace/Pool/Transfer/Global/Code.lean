import M0.Code.PoolZeroImage
import M0.Runtime.Kspace.Pool.Transfer.Code
import M0.Runtime.Kspace.Pool.GlobalSearch.Spec
import M0.Runtime.Kspace.Pool.Remove.Code
import M0.Runtime.Kspace.Pool.Split.Code
import M0.Runtime.Kspace.Pool.Finish.Code

/-! All covered paths inside the global alloc_chunk instantiation.
The count for order zero is loaded without computing an index. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early

def zeroPC := rv_pc% KA.globalAllocChunk [16]
def zero := rv_sites% KA.poolZeroSnapshot [zeroPC,Remove.entry]
def push := GlobalCall.prologue ++ GlobalCall.check
def inspect := zero ++ GlobalSearch.sites
def selectSites := push ++ inspect
def beginPC (req : Nat) := if req = 0 then zeroPC else GlobalCall.exitPC
def exitSearch (k : Nat) := Search.exitPC KA.globalAllocChunk 32 k
def finishRows := Split.rows ++ Finish.rows
def bodyRows := Remove.rows ++ finishRows
def rows := code selectSites ++ bodyRows ++ GlobalReturn.allRows

end M0.Runtime.Kspace.Pool.Transfer.Global
