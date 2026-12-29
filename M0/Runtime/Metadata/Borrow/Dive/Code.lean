import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Skip.Code

/-! The non-leaf branch following the shared LD, ANDI and BNE.
The eight new PCs compute the child address and call the walker. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL M0.Early
open Walk (loadPC)

def startPC := rv_next% loadPC [3]
def returnPC := rv_next% startPC [8]

def sites : List Site := rv_sites% KA.metadataSnapshot [startPC,returnPC]
def rows := Early.code sites

theorem size : rows.length = 8 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Dive
