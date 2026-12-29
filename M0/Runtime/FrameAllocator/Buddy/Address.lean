import M0.Runtime.FrameAllocator.Buddy
import M0.Runtime.FrameAllocator.Add.Code

/-! The size snapshot and locked pool can be linked in either order.
The linked instructions still have to reach both addresses. -/
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL M0.Early Metadata.Borrow

def base := KA.globalPoolSize
def lock := KA.globalPool
def set := lock + 8
def totalOffset := BitVec.ofNat 12 buddyTableBytes
def totalVA := set + totalOffset.signExtend 64
def totalPA := physical totalVA

theorem linked : physical base = buddySizePA ∧ physical lock = buddyLockPA ∧
    physical set = buddyListsPA ∧ totalPA.toNat = buddyListsPA.toNat + buddyTableBytes ∧
    apart buddySizePA 8 buddyLockPA buddyPoolBytes :=
  by decide +kernel

end M0.Runtime.FrameAllocator.Buddy
