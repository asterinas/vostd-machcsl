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
  | .root => lowPC .root + 28
  | .middle => lowPC .middle + 24
  | .last => lowPC .last + 24

def commitPC : Level → PAddr
  | .root => lowPC .root + 56
  | .middle => lowPC .middle + 58
  | .last => Capture.setupPC + 0xb8

def failurePC := Lookup.missPC + 0x36c

def checks : Level → Lane → List Site
  | .root, .low => rv_sites% KA.metadataSnapshot [lowPC .root,highPC .root]
  | .root, .high => rv_sites% KA.metadataSnapshot [highPC .root,highPC .root+28]
  | .middle, .low => rv_sites% KA.metadataSnapshot [lowPC .middle,highPC .middle]
  | .middle, .high => rv_sites% KA.metadataSnapshot [highPC .middle,highPC .middle+24]
  | .last, .low => rv_sites% KA.metadataSnapshot [lowPC .last,highPC .last]
  | .last, .high => rv_sites% KA.metadataSnapshot [highPC .last,highPC .last+24]

def finish : Level → Lane → List Site
  | .root, _ => []
  | .middle, .low => rv_sites% KA.metadataSnapshot [commitPC .middle-4,commitPC .middle]
  | .middle, .high => rv_sites% KA.metadataSnapshot [highPC .middle+24,highPC .middle+30]
  | .last, .low => rv_sites% KA.metadataSnapshot [commitPC .last-4,commitPC .last]
  | .last, .high => rv_sites% KA.metadataSnapshot [highPC .last+24,highPC .last+30]

def rowsAt (l : Level) :=
  Early.code (checks l .low) ++ Early.code (checks l .high) ++
    Early.code (finish l .low) ++ Early.code (finish l .high)
def rows := rowsAt .root

theorem size (l : Level) :
    (rowsAt l).length = (if l = .root then 18 else 19) ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Choose
