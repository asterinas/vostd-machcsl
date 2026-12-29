import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Walk.Code

/-! One non-recursive iteration, in execution order. -/
namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL M0.Early
open Root (dfsPC)
open Walk (loadPC)

def advancePC := rv_next% dfsPC [25]
def exitPC := rv_next% dfsPC [48]

def sites : List Site :=
  (rv_sites% KA.metadataSnapshot [loadPC,rv_next% dfsPC [30]]) ++ (rv_sites% KA.metadataSnapshot [advancePC,loadPC])

def rows := Early.code sites

end M0.Runtime.Metadata.Borrow.Skip
