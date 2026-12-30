import Verification.M0.Format.Dots
import M0.Runtime.Kspace.Spec

/-! Check the allocator's log record, its method pointer and the
De Bruijn constant and lookup table against the same loaded ELF. -/
namespace M0.Artifact
open M0.Runtime M0.Runtime.Format

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

/-- Only the terminating tag of the nested range varies with the caller. -/
theorem formatEnding (d : LogSite) : Console.EndBytes image d := by
  refine ⟨?_,?_,?_,?_⟩
  · cases d <;> unfold Literal <;> constructor <;> kernel_rfl
  all_goals
    unfold Literal
    constructor <;> kernel_rfl

theorem accountImage : FrameAllocator.Account.ImageOK image := by
  refine ⟨⟨⟨?_,?_⟩,?_,formatEnding .allocator⟩,dots,
    ⟨by kernel_rfl,by kernel_rfl,?_,by kernel_rfl⟩,?_⟩
  · unfold Literal
    constructor <;> kernel_rfl
  · decide +kernel
  · constructor <;> unfold Literal <;> constructor <;> kernel_rfl
  · unfold Literal
    constructor <;> kernel_rfl
  · constructor <;> unfold Literal <;> constructor <;> kernel_rfl

/-- Check the page-table log, the indirect allocation target, the cache
and both the local pool borrow flag and list sizes against the ELF. -/
theorem kspaceImage : Kspace.ImageOK image := by
  refine ⟨accountImage,?_,Kspace.Next.ImageOK.ofFeed accountImage.method ?_ ?_,?_,?_⟩
  · unfold Console.Inline.Text
    kernel_rfl
  · unfold Literal
    constructor <;> kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · constructor <;> unfold Literal <;> constructor <;> kernel_rfl

end M0.Artifact
