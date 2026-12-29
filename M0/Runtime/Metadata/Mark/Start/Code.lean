import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Scan.Code

/-! Both allocator scan exits read the same publication flag. One path
branches away on failure, the other jumps to the common body on success. -/
namespace M0.Runtime.Metadata.Mark.Start
open MachCSL M0.Early M0.Bare

def entry (high : Bool) := if high then Scan.donePC else Scan.emptyPC
def countPC := rv_next% Scan.donePC [6]
def loopPC := rv_next% Scan.donePC [109]
def exitPC := rv_next% loopPC [105]

def filled := rv_sites% KA.metadataSnapshot [Scan.donePC,countPC]
def empty := rv_sites% KA.metadataSnapshot [Scan.emptyPC,rv_next% Scan.emptyPC [6]]
def body := rv_sites% KA.metadataSnapshot [countPC,rv_next% Scan.donePC [22]]

def header (high : Bool) := if high then filled else empty
def sites (high : Bool) := header high ++ body
def allSites := filled ++ empty ++ body
def rows := Early.code allSites

theorem size : rows.length = 28 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Mark.Start
