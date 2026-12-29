import M0.Code.MetadataImage
import M0.Runtime.Metadata.Scan.Code

/-! After a constructor call the success path jumps back to the
iterator. The right-hand candidate can bypass the initial spill
and share the last three save instructions and call site. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL M0.Early

def pendingPC := Scan.headerPC+24
def reloadPC := Scan.savePC+16

def unpack := rv_sites% KA.metadataSnapshot [Scan.returnPC,Scan.returnPC+16]
def fetch := rv_sites% KA.metadataSnapshot [pendingPC,pendingPC+18]
def miss := rv_sites% KA.metadataSnapshot [pendingPC+18,pendingPC+24]
def added := unpack ++ fetch ++ miss
def extra := Early.code added
def sites := Scan.sites ++ added
def rows := Early.code sites

theorem size : extra.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.ResumeScan
