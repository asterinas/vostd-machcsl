import M0.Code.Advance
import M0.Layout.PcRel
import M0.Code.MetadataImage
import M0.Runtime.Metadata.DescriptorRegion

/-! The linked closure call at the end of the descriptor loop and the
entry block of OSTD's boot page table borrower. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL M0.Early

def entry : PAddr := KA.bootBorrow
def guardPC : PAddr := KA.incGuard
def returnPC := rv_next% Descriptor.exitPC [11]
def guardReturn := rv_next% entry [17]

def callSites : List Site := rv_sites% KA.metadataSnapshot [Descriptor.exitPC,returnPC]
def enterSites : List Site := rv_sites% KA.metadataSnapshot [entry,guardReturn]
def sites := callSites ++ enterSites

theorem size : sites.length = 28 ∧ (sites.map Site.pc).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow
