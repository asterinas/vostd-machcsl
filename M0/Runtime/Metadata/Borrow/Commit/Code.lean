import M0.Runtime.Metadata.Borrow.Choose.Code

/-! On success advance one cursor before unlocking and calling memset.
Failure releases the same lock and calls Option::unwrap_failed. -/
namespace M0.Runtime.Metadata.Borrow.Commit
open MachCSL M0.Early
open Reserve (Level)
open Choose (commitPC failurePC)

def memsetPC := Blocks.fillStart
def returnPC (l : Level) := commitPC l + 38
def panicPC := failurePC + 16 + 0x22000 + (-0x628)
def unreachablePC := failurePC + 24
def location := failurePC + 8 + 0x25000 + 0x714

def snapshot : Binary.Snapshot :=
  [⟨(commitPC .root).toNat,40,0x1423792080e700022097458185226605017d8433000a80230310000fe188956e650500c57db3767d⟩,
   ⟨(commitPC .middle).toNat,40,0x1423576080e700022097458185226605017d8433000a80230310000fe188956e650500c57db3767d⟩,
   ⟨(commitPC .last).toNat,40,0x14238f0080e700023097458185226605017d8433000a80230310000fe188956e650500c57db3767d⟩,
   ⟨failurePC.toNat,26,0x44019d8080e7000220977145051300025517000a80230310000f⟩]

def success : Level → List Site
  | .root => rv_sites% snapshot [commitPC .root,returnPC .root]
  | .middle => rv_sites% snapshot [commitPC .middle,returnPC .middle]
  | .last => rv_sites% snapshot [commitPC .last,returnPC .last]

def failure : List Site := rv_sites% snapshot [failurePC,unreachablePC]
def rowsAt (l : Level) := Early.code (success l) ++ Early.code failure
def rows := rowsAt .root

theorem size (l : Level) : (rowsAt l).length = 19 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Commit
