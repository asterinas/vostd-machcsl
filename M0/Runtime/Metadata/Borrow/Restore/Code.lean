import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Unlock.Code

namespace M0.Runtime.Metadata.Borrow.Restore
open MachCSL M0.Early
open Unlock (restoredPC)

def sites : List Site := rv_sites% KA.metadataSnapshot [restoredPC,rv_next% restoredPC [16]]
def rows := Early.code sites

theorem size : rows.length = 16 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Restore
