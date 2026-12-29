import M0.Runtime.FrameAllocator.Iterator.Code
import M0.Runtime.FrameAllocator.Feed.Code

/-! After the trait call, rebuild the scratch-register constants and
advance past the empty second slot of the innermost iterator. -/
namespace M0.Runtime.FrameAllocator.Resume
open MachCSL M0.Early

def entry := Feed.returnPC

def window : Binary.Snapshot :=
  [⟨entry.toNat,34,0x8936b51567a2409904010f934f094ea114810e130d81039306810313030102934805⟩]

def reset := rv_sites% window [entry,entry+32]
def added := reset ++ Iterator.exhausted
def extraRows := Early.code added
def sites := added ++ Iterator.sites
def rows := Early.code sites

theorem size : extraRows.length = 13 ∧ rows.length = 108 ∧
    (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Resume
