import M0.Runtime.Kspace.Table.Cached.Close
import M0.Runtime.Kspace.Table.Cursor.Spec

/-! The constructor's ordinary return supplies the complete input for
the next cursor. The maximum physical address is the published upper
bound retained through every preceding allocator invocation. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {img : Image} {b : BootConfig} {regs : RegMap} {t : State} {root : PAddr}
    {x : BitVec 32} {l : BitVec 8} {n : BitVec 16} {d : Nat} {y : View}
    {inv : Cached.Inventory} {history : Refill.History}

theorem Cached.Closed.cursor (h : Cached.Closed img b regs t root x l n inv y history)
    (room : Cursor.Room d) (stack : regs.get 2 = Stack.addr d) (range : Cursor.Range b.limit) :
    Cursor.Ready t root b.limit x d := by
  obtain ⟨_,done⟩ := h.trace
  exact ⟨room,(done.restored 2 (by decide)).trans stack,h.gp,done.result,h.space,h.guard,
    h.ready.pages.bounds.endAt,range⟩

namespace Boot

def cursorDepth := (physical Next.sp).toNat - initStackPA.toNat

theorem cursorStack : Next.sp = Stack.addr cursorDepth := by kernel_rfl

theorem cursorRoom : Cursor.Room cursorDepth := by constructor <;> decide +kernel

end Boot
end M0.Runtime.Kspace.Table
