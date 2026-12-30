import M0.Runtime.Kspace.Table.Boot.Completion
import M0.Runtime.Kspace.Table.Cursor.Entry
import M0.Runtime.Kspace.Table.Cursor.Bounds

/-! Return of the complete root to the OSTD mapping caller. The caller
may immediately enter the direct-map cursor with the same root, stack
and CPU-local guard. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Replenish.Cycle (RootPage)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {img : Image} {b : BootConfig} {t : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32}

theorem resumed : resumedPC = Cursor.entry := by kernel_rfl

theorem Completed.cursor (h : Completed img b t r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Cursor.Ready t a b.limit x cursorDepth := by
  obtain ⟨regs,_,sp,closed,_⟩ := h
  exact closed.cursor cursorRoom (sp.trans cursorStack) (.ofPlan p cov)

theorem Completed.page (h : Completed img b t r a x) : RootPage b a r (result b r a) := by
  obtain ⟨_,_,_,_,_,page⟩ := h
  exact page

theorem Completed.accounting (h : Completed img b t r a x) (hit : Refill.granted b) :
    (result b r a).cache.pending.length = 7 ∧ (result b r a).history.bytes = 264 * 4096 ∧
    (result b r a).cache.count.toNat + 257 * 4096 = Drain.availableBytes b (Mapping.remaining b) := by
  obtain ⟨_,_,_,closed,_⟩ := h
  exact Replenish.Cycle.accounting (out := result b r a) (f := linked a)
    (inv := inventory b r a) (y := Refill.view b) hit rfl closed

end M0.Runtime.Kspace.Table.Boot
