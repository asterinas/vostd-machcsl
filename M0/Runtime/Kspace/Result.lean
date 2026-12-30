import M0.Runtime.Kspace.Proof
import M0.Runtime.FrameAllocator.Drain.Transport

/-! The first batch request misses in the local lists. The full global
memory invariant still holds at the fallback branch. -/
namespace M0.Runtime.Kspace.Post
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {img : Image} {b : BootConfig} {c : Cursors} {s t : State}

theorem shape (h : Post img s t) : Shape s.mem t.mem := by
  obtain ⟨_,_,_,done,step,_,refill,pool⟩ := h.trace
  exact (done.shape.trans step.writes.toShape).trans (refill.writes.toShape.trans pool.shape)

theorem published (h : Post img s t) (p : Plan b) (old : Drain.Published b c s.mem) :
    Drain.Published b c t.mem := by
  exact ⟨old.descriptors.transport h.shape (fun _ frame => h.descriptor p frame),h.stored p old.stored,
    h.keep old.total,h.keep old.count,old.exactSize,old.sum,h.keep old.lockWord,
    old.covers,old.unique,old.distinct⟩

end M0.Runtime.Kspace.Post
