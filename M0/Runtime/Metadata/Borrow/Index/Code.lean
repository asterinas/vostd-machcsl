import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Setup.Code

namespace M0.Runtime.Metadata.Borrow.Index
open MachCSL M0.Early

def loadPC := Setup.loopPC + 30

def sites : List Site := rv_sites% KA.metadataSnapshot [Setup.loopPC,loadPC]
def rows := Early.code sites

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Index
