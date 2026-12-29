import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Capture.Code

/-! Set up the loop over descriptor pages and jump to its first test. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL M0.Early
open Capture (setupPC)

def loopPC := setupPC + 0x128
def sites : List Site := rv_sites% KA.metadataSnapshot [setupPC,setupPC+0x5e]
def rows := Early.code sites

theorem size : rows.length = 34 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Setup
