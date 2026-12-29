import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Dive.Code

/-! After the recursive walk, pack the child PA and flags on the
parent frame and call the RISC-V implementation of PteTrait.from_repr. -/
namespace M0.Runtime.Metadata.Borrow.Update
open MachCSL M0.Early

def fromReprPC := KA.pteFromRepr
def returnPC := rv_next% Dive.returnPC [8]

def sites : List Site := rv_sites% KA.metadataSnapshot [Dive.returnPC,returnPC]
def rows := Early.code sites

theorem size : rows.length = 8 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Update
