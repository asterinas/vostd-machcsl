import Verification.M0.Image
import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Anchor

/-! First /chosen separator and frame for every file and payload mask.
The comparison checks every live register and stack word, not just
the next PC. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open M0.Artifact (image)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

theorem linked : Linked image := by
  intro dt mask
  kernel_rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
