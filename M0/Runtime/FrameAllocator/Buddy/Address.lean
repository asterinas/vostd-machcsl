import M0.Runtime.FrameAllocator.Buddy
import M0.Runtime.FrameAllocator.Add.Code

/-! The size snapshot precedes the lock and the global buddy set.
The same physical BSS interval is used throughout allocator startup. -/
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL M0.Early Metadata.Borrow

def base := Add.entry + 0xce + 0x38000 + 0x6e
def lock := base + 8
def set := base + 16

theorem linked : physical base = buddyPA ∧ physical lock = buddyPA + 8 ∧
    physical set = buddyPA + 16 := by decide +kernel

end M0.Runtime.FrameAllocator.Buddy
