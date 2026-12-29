import M0.Runtime.Metadata.Borrow.Commit.Code
import M0.Runtime.Metadata.Borrow.Encode.Code

/-! After a successful memset the caller constructs the page-table
variant, calls from_repr and stores the returned descriptor. -/
namespace M0.Runtime.Metadata.Borrow.Pack
open MachCSL M0.Early
open Reserve (Level)

def storePC (l : Level) := Commit.returnPC l + 18
def nextPC (l : Level) := storePC l + 4

def snapshot : Binary.Snapshot :=
  [⟨(Commit.returnPC .root).toNat,24,0x6dc600ad3023fa2080e70000b097459110a8f8ee07911423⟩,
   ⟨(Commit.returnPC .middle).toNat,24,0x6dc600ad3023d86080e70000b097458d10a8f8ee07911423⟩,
   ⟨(Commit.returnPC .last).toNat,24,0x6dc600ad3023100080e70000b097458910a8f8ee07911423⟩]

def sites : Level → List Site
  | .root => rv_sites% snapshot [Commit.returnPC .root,storePC .root]
  | .middle => rv_sites% snapshot [Commit.returnPC .middle,storePC .middle]
  | .last => rv_sites% snapshot [Commit.returnPC .last,storePC .last]

def rowsAt (l : Level) := Early.code (sites l)
def rows := rowsAt .root

theorem size (l : Level) : (rowsAt l).length = 6 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Pack
