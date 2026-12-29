import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Update.Code

/-! The compressed jump immediately following the parent PTE store.
The target ADDI/BEQ pair reuses the cursor loop's decoded sites. -/
namespace M0.Runtime.Metadata.Borrow.Unwind
open MachCSL M0.Early

def jumpPC := Update.returnPC + 4

def jumpSites : List Site := rv_sites% KA.metadataSnapshot [jumpPC,jumpPC+2]
def rows := Early.code jumpSites
def edgeSites := jumpSites ++ Skip.sites.drop 3

theorem size : rows.length = 1 ∧ edgeSites.length = 3 := by decide +kernel

end M0.Runtime.Metadata.Borrow.Unwind
