import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Capture.Code

/-! Set up the loop over descriptor pages and jump to its first test. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL M0.Early
open Capture (setupPC)

def loopPC := rv_next% setupPC [104]
def sites : List Site := rv_sites% KA.metadataSnapshot [setupPC,rv_next% setupPC [34]]
def rows := Early.code sites

theorem size : rows.length = 34 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Setup
