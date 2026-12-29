import M0.Code.Advance
import M0.Layout.DecodedAddress
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Choose.Code

/-! On success advance one cursor before unlocking and calling memset.
Failure releases the same lock and calls Option::unwrap_failed. -/
namespace M0.Runtime.Metadata.Borrow.Commit
open MachCSL M0.Early
open Reserve (Level)
open Choose (commitPC failurePC)

def memsetPC := Blocks.fillStart
def returnPC : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [242]
  | .middle => rv_pc% KA.bootBorrow [418]
  | .last => rv_pc% KA.bootBorrow [125]

def panicPC := KA.unwrapFailed
def unreachablePC := rv_next% failurePC [6]
def location := rv_addr% KA.metadataSnapshot [rv_next% failurePC [2], rv_next% failurePC [3]]

def success : Level → List Site
  | .root => rv_sites% KA.metadataSnapshot [commitPC .root,returnPC .root]
  | .middle => rv_sites% KA.metadataSnapshot [commitPC .middle,returnPC .middle]
  | .last => rv_sites% KA.metadataSnapshot [commitPC .last,returnPC .last]

def failure : List Site := rv_sites% KA.metadataSnapshot [failurePC,unreachablePC]
def rowsAt (l : Level) := Early.code (success l) ++ Early.code failure
def rows := rowsAt .root

theorem size (l : Level) : (rowsAt l).length = 19 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Commit
