import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Skip.Code

/-! The common return path from a walker frame. -/
namespace M0.Runtime.Metadata.Borrow.Finish
open MachCSL M0.Early
open Skip (exitPC)

def sites : List Site := rv_sites% KA.metadataSnapshot [exitPC,rv_next% exitPC [11]]
def rows := Early.code sites

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Finish
