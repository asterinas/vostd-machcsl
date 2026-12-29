import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Leaf.Code
import M0.Runtime.Metadata.Borrow.Guard.Code

/-! After the last descriptor, the borrower releases the spin lock,
calls dec_guard_count, then returns through its saved stack frame. -/
namespace M0.Runtime.Metadata.Borrow.Unlock
open MachCSL M0.Early

def restoredPC := rv_next% Leaf.done [6]

def sites : List Site := rv_sites% KA.metadataSnapshot [Leaf.done,restoredPC]
def rows := Early.code sites

theorem size : rows.length = 6 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Unlock
