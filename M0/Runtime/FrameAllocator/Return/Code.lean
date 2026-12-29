import M0.Runtime.FrameAllocator.Find.Code

/-! End of frame::allocator::init. Eight LDs use full-width offsets,
five C.LDSP instructions complete the restore, then SP and RA return. -/
namespace M0.Runtime.FrameAllocator.Return
open MachCSL M0.Early

def entry := Find.stop
def exitPC := Take.returnPC

def window : Binary.Snapshot :=
  [⟨entry.toNat,50,0x26978082240101136dfe7d1e7cbe7c5e7bfe20013b0320813a8321013a032181398322013903228134832301340323813083⟩]

def sites := rv_sites% window [entry,entry+48]
def rows := Early.code sites

theorem size : rows.length = 15 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Return
