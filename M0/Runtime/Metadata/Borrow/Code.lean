import M0.Runtime.Metadata.DescriptorRegion

/-! The linked closure call at the end of the descriptor loop and the
entry block of OSTD's boot page table borrower. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL M0.Early

def entry : PAddr := 0xffffffff80255a86
def guardPC : PAddr := 0xffffffff80267fc6
def returnPC := Descriptor.exitPC + 0x1a
def guardReturn := entry + 0x26

def snapshot : Binary.Snapshot :=
  [⟨Descriptor.exitPC.toNat,26,0x628080e7fffea09708a8f4b2f0aeecaa0810100c0828f02eec26⟩,
   ⟨entry.toNat,38,0x522080e700012097842afceee16ae566e962ed5ef15af556f952fd4ee1cae5a6e9a2ed867115⟩]

def callSites : List Site := rv_sites% snapshot [Descriptor.exitPC,returnPC]
def enterSites : List Site := rv_sites% snapshot [entry,guardReturn]
def sites := callSites ++ enterSites

theorem size : sites.length = 28 ∧ (sites.map Site.pc).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow
