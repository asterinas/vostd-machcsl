import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Index.Code

namespace M0.Runtime.Metadata.Borrow.Lookup
open MachCSL M0.Early

def missPC := Index.loadPC + 18
def hitPC := Index.loadPC + 0x206

def sites : List Site := rv_sites% KA.metadataSnapshot [Index.loadPC,missPC]
def rows := Early.code sites

theorem size : rows.length = 5 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Lookup
