import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Commit.Code
import M0.Runtime.Metadata.Borrow.Encode.Code

/-! After a successful memset the caller constructs the page-table
variant, calls from_repr and stores the returned descriptor. -/
namespace M0.Runtime.Metadata.Borrow.Pack
open MachCSL M0.Early
open Reserve (Level)

def storePC : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [248]
  | .middle => rv_pc% KA.bootBorrow [424]
  | .last => rv_pc% KA.bootBorrow [131]

def nextPC : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [249]
  | .middle => rv_pc% KA.bootBorrow [425]
  | .last => rv_pc% KA.bootBorrow [132]

def sites : Level → List Site
  | .root => rv_sites% KA.metadataSnapshot [Commit.returnPC .root,storePC .root]
  | .middle => rv_sites% KA.metadataSnapshot [Commit.returnPC .middle,storePC .middle]
  | .last => rv_sites% KA.metadataSnapshot [Commit.returnPC .last,storePC .last]

def rowsAt (l : Level) := Early.code (sites l)
def rows := rowsAt .root

theorem size (l : Level) : (rowsAt l).length = 6 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Pack
