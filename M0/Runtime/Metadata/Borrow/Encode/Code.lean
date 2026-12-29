import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Update.Code

/-! The pointer variant (tag = 1) of PteTrait.from_repr. The
trailing halfword closes the fetch window for the compressed JR. -/
namespace M0.Runtime.Metadata.Borrow.Encode
open MachCSL M0.Early

def sites : List Site := rv_sites% KA.metadataSnapshot [Update.fromReprPC,rv_next% Update.fromReprPC [26]]
def rows := Early.code sites

theorem size : rows.length = 26 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Encode
