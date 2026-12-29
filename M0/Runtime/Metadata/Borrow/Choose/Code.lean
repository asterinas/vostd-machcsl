import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Reserve.Code

/-! Both cursor checks are present at all three allocation sites. The
root version forms the cursor address before branching. The other two
choose that address after a successful branch. -/
namespace M0.Runtime.Metadata.Borrow.Choose
open MachCSL M0.Early
open Reserve (Level lowPC)

inductive Lane where
  | low
  | high
  deriving DecidableEq

def highPC : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [220]
  | .middle => rv_pc% KA.bootBorrow [394]
  | .last => rv_pc% KA.bootBorrow [320]

def commitPC : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [229]
  | .middle => rv_pc% KA.bootBorrow [405]
  | .last => rv_pc% KA.bootBorrow [112]

def failurePC := rv_pc% KA.bootBorrow [451]

/-- At the root the selected address is ready on both edges. The two
other allocation sites have distinct continuations for the two pools. -/
def selectedPC : Level → Lane → PAddr
  | .root, _ => commitPC .root
  | .middle, .low => rv_pc% KA.bootBorrow [404]
  | .middle, .high => rv_pc% KA.bootBorrow [402]
  | .last, .low => rv_pc% KA.bootBorrow [111]
  | .last, .high => rv_pc% KA.bootBorrow [328]

def checks : Level → Lane → List Site
  | .root, .low => rv_sites% KA.metadataSnapshot [lowPC .root,highPC .root]
  | .root, .high => rv_sites% KA.metadataSnapshot [highPC .root,commitPC .root]
  | .middle, .low => rv_sites% KA.metadataSnapshot [lowPC .middle,highPC .middle]
  | .middle, .high => rv_sites% KA.metadataSnapshot [highPC .middle,selectedPC .middle .high]
  | .last, .low => rv_sites% KA.metadataSnapshot [lowPC .last,highPC .last]
  | .last, .high => rv_sites% KA.metadataSnapshot [highPC .last,selectedPC .last .high]

def finish : Level → Lane → List Site
  | .root, _ => []
  | .middle, .low => rv_sites% KA.metadataSnapshot [selectedPC .middle .low,commitPC .middle]
  | .middle, .high => rv_sites% KA.metadataSnapshot [selectedPC .middle .high,selectedPC .middle .low]
  | .last, .low => rv_sites% KA.metadataSnapshot [selectedPC .last .low,commitPC .last]
  | .last, .high => rv_sites% KA.metadataSnapshot [selectedPC .last .high,rv_pc% KA.bootBorrow [330]]

def rowsAt (l : Level) :=
  Early.code (checks l .low) ++ Early.code (checks l .high) ++
    Early.code (finish l .low) ++ Early.code (finish l .high)
def rows := rowsAt .root

theorem size (l : Level) :
    (rowsAt l).length = (if l = .root then 18 else 19) ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Choose
