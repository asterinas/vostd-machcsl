import M0.Runtime.Metadata.SegmentSites
import M0.Runtime.Metadata.Scan.Code

/-! The single-frame exit copies the upper endpoint from a2.
The multiple-frame exit already has it in t1. Both paths share the
three stores and all reloads in the common success epilogue. -/
namespace M0.Runtime.Metadata.ReturnSegment
open MachCSL M0.Early

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

def movePCAt (k : SegmentKind) := k.base + 0x156
def storesPCAt (k : SegmentKind) := movePCAt k + 2
def popPCAt (k : SegmentKind) := k.base + 0x40
def entryAt (k : SegmentKind) (onePage : Bool) := if onePage then movePCAt k else storesPCAt k

abbrev movePC := movePCAt .early
abbrev storesPC := storesPCAt .early
abbrev popPC := popPCAt .early

def window : Binary.Snapshot :=
  [⟨movePC.toNat,18,0x55f9bdf10005002300653823013534238332⟩,
   ⟨popPC.toNat,32,0xfa63808261096de27d027ca27c427be26b066aa66a4669e6790674a6744670e6⟩]

def move := rv_sites% window [movePC,storesPC]
def save := rv_sites% window [storesPC,storesPC+14]
def pop := rv_sites% window [popPC,popPC+30]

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
