import Verification.M0.Format.Info
import M0.Runtime.Format.Dots

/-! The separator between the range endpoints is loaded from the ELF. -/
namespace M0.Artifact
open M0.Runtime.Format

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem dots : Console.Dots image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

end M0.Artifact
