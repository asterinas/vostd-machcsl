import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Acquire.Code

/-! The lazy constructor reads SATP and calls the depth-first walker. -/
namespace M0.Runtime.Metadata.Borrow.Root
open MachCSL M0.Early M0.Bare
open Acquire (initPC)

def dfsPC := KA.bootDfs
def returnPC := rv_next% initPC [7]

def csr : Row := rv_row% KA.metadataSnapshot [initPC]
def body : List Site := rv_sites% KA.metadataSnapshot [rv_next% initPC [1],returnPC]
def rows := (initPC,csr) :: Early.code body

theorem size : rows.length = 7 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Root
