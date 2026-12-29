import M0.Code.MetadataImage
import M0.Runtime.Metadata.SegmentSites
import M0.Runtime.Metadata.Scan.Code

/-! The single-frame exit copies the upper endpoint from a2.
The multiple-frame exit already has it in t1. Both paths share the
three stores and all reloads in the common success epilogue. -/
namespace M0.Runtime.Metadata.ReturnSegment
open MachCSL M0.Early

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

def movePCAt (k : SegmentKind) := k.relocate (rv_pc% KA.segmentEarly [118])
def storesPCAt (k : SegmentKind) := k.relocate (rv_pc% KA.segmentEarly [119])
def popPCAt (k : SegmentKind) := k.relocate (rv_pc% KA.segmentEarly [26])
def entryAt (k : SegmentKind) (onePage : Bool) := if onePage then movePCAt k else storesPCAt k

abbrev movePC := movePCAt .early
abbrev storesPC := storesPCAt .early
abbrev popPC := popPCAt .early

def move := rv_sites% KA.metadataSnapshot [movePC,storesPC]
def save := rv_sites% KA.metadataSnapshot [storesPC,rv_pc% KA.segmentEarly [123]]
def pop := rv_sites% KA.metadataSnapshot [popPC,rv_pc% KA.segmentEarly [41]]

def moveAt (k : SegmentKind) := k.atKind move
def saveAt (k : SegmentKind) := k.atKind save
def popAt (k : SegmentKind) := k.atKind pop
def sharedAt (k : SegmentKind) := saveAt k ++ popAt k
def sitesAt (k : SegmentKind) (onePage : Bool) :=
  if onePage then moveAt k ++ sharedAt k else sharedAt k
def rowsAt (k : SegmentKind) (onePage : Bool) := Early.code (sitesAt k onePage)

theorem sizeAt (k : SegmentKind) :
    (rowsAt k true).length = 20 ∧ ((rowsAt k true).map Prod.fst).Nodup := by
  cases k <;> decide +kernel

theorem suffixAt (k : SegmentKind) : rowsAt k false = (rowsAt k true).tail := by kernel_rfl

abbrev entry := entryAt .early
abbrev sites := sitesAt .early
abbrev rows := rowsAt .early

theorem size : (rows true).length = 20 ∧ ((rows true).map Prod.fst).Nodup := sizeAt .early
theorem suffix : rows false = (rows true).tail := suffixAt .early

end M0.Runtime.Metadata.ReturnSegment
