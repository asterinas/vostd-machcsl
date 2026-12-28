import Verification.M0.Regression.Width.File

namespace M0.WidthProbe
open MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def loopPlan : Feature.Plan := extension_plan% target

theorem loopOK : loopPlan.valid image target := by check_isa_plan
theorem stable : loopPlan.stable target = true := by kernel_rfl

check_traversal target as traversal

end M0.WidthProbe
