import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Code

/-! The first successful return publishes the metadata interval before
the allocator is locked again. The trap on a nonzero result is unexecuted. -/
namespace M0.Runtime.Metadata.Track
open MachCSL M0.Early M0.Bare

def startBase := PcRel.upper (rv_next% Borrow.returnPC [2]) KA.minPaddr
def startOffset := PcRel.lo12 (rv_next% Borrow.returnPC [2]) KA.minPaddr
def limitBase := PcRel.upper (rv_next% Borrow.returnPC [3]) KA.maxPaddr
def limitOffset := PcRel.lo12 (rv_next% Borrow.returnPC [3]) KA.maxPaddr

def exitPC := rv_next% Borrow.returnPC [15]
def sites := rv_sites% KA.metadataSnapshot [Borrow.returnPC,exitPC]
def rows := Early.code sites

theorem size : rows.length = 15 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Track
