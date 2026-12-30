import Verification.M0.Traversal
import Verification.M0.Regression.Independent

/-! Check both root searches and noncanonical children with memory before /cpus. -/
namespace M0.IndependentSource
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "short_source%" : term =>
  return fileExpr (MachCSL.Binary.File.pack (Independent.encode 1 true none [] true))

def tree : File := short_source%

check_memory tree as count, memoryProof
check_route tree as route, enterProof, walkProof

example : metadata image tree route.children 1 = true := by kernel_rfl

end M0.IndependentSource
