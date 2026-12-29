import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Publish.Code

/-! Dereference the closure's captured descriptor count, save it for the
mapping loop, and skip that loop if the count is zero. -/
namespace M0.Runtime.Metadata.Borrow.Capture
open MachCSL M0.Early

def setupPC := rv_pc% KA.bootBorrow [47]
def emptyPC := rv_next% Publish.exitPC [4]

def sites : List Site := rv_sites% KA.metadataSnapshot [Publish.exitPC,emptyPC]
def rows := Early.code sites

theorem size : rows.length = 4 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Capture
