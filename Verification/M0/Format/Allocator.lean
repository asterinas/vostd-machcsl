import Verification.M0.Format.Dots
import M0.Runtime.FrameAllocator.Account.Spec

/-! Check the allocator's log record, its method pointer and the
De Bruijn constant and lookup table against the same loaded ELF. -/
namespace M0.Artifact
open M0.Runtime M0.Runtime.Format

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

theorem accountImage : FrameAllocator.Account.ImageOK image := by
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,dots,?_,?_⟩
  · unfold Literal
    constructor <;> kernel_rfl
  · decide +kernel
  all_goals constructor <;> unfold Literal <;> constructor <;> kernel_rfl

end M0.Artifact
