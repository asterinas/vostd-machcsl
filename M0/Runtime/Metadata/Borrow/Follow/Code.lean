import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Descend.Code

/-! Valid parent pointers take a different inlined search path. The
final test examines only the low byte and branches to the leaf call
when the destination has no valid translation. -/
namespace M0.Runtime.Metadata.Borrow.Follow
open MachCSL M0.Early
open Reserve (Level)

def entry : Level → PAddr
  | .root => Lookup.hitPC
  | .middle => Descend.fallthrough .root
  | .last => Descend.fallthrough .middle

def present : Level → PAddr
  | .root => entry .middle
  | .middle => entry .last
  | .last => rv_pc% KA.bootBorrow [444]

def dest (l : Level) (pte : PAddr) :=
  if pte &&& 1 != 0 then present l else Descend.exitPC l

def sites : Level → List Site
  | .root => rv_sites% KA.metadataSnapshot [entry .root,Descend.exitPC .root]
  | .middle => rv_sites% KA.metadataSnapshot [entry .middle,Descend.exitPC .middle]
  | .last => rv_sites% KA.metadataSnapshot [entry .last,present .last]

def rowsAt (l : Level) := Early.code (sites l)
def rows := rowsAt .root ++ rowsAt .middle ++ rowsAt .last

theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Follow
