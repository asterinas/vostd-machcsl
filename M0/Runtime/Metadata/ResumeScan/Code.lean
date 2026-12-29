import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Scan.Code

/-! After a constructor call the success path jumps back to the
iterator. The right-hand candidate can bypass the initial spill
and share the last three save instructions and call site. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL M0.Early

def pendingPC := rv_next% Scan.headerPC [8]
def reloadPC := rv_next% Scan.savePC [6]

def unpack := rv_sites% KA.metadataSnapshot [Scan.returnPC,rv_next% Scan.returnPC [6]]
def fetch := rv_sites% KA.metadataSnapshot [pendingPC,rv_next% pendingPC [6]]
def miss := rv_sites% KA.metadataSnapshot [rv_next% pendingPC [6],rv_next% pendingPC [8]]
def added := unpack ++ fetch ++ miss
def extra := Early.code added
def sites := Scan.sites ++ added
def rows := Early.code sites

theorem size : extra.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.ResumeScan
