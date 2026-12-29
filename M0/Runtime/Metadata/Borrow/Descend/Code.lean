import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Install.Code

/-! After installing an empty table, load the next entry and branch to
the next allocation site or the leaf constructor. The compiler uses LD
for intermediate entries and LBU for the leaf validity test. -/
namespace M0.Runtime.Metadata.Borrow.Descend
open MachCSL M0.Early
open Reserve (Level)

def leafPC := rv_pc% KA.bootBorrow [139]
def fallthrough : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [256]
  | .middle => rv_pc% KA.bootBorrow [432]
  | .last => leafPC

def exitPC : Level → PAddr
  | .root => Reserve.request .middle
  | .middle => Reserve.request .last
  | .last => leafPC

def sites : Level → List Site
  | .root => rv_sites% KA.metadataSnapshot [Install.exitPC .root,fallthrough .root]
  | .middle => rv_sites% KA.metadataSnapshot [Install.exitPC .middle,fallthrough .middle]
  | .last => rv_sites% KA.metadataSnapshot [Install.exitPC .last,fallthrough .last]

def rowsAt (l : Level) := Early.code (sites l)

theorem size (l : Level) : (rowsAt l).length = 7 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Descend
