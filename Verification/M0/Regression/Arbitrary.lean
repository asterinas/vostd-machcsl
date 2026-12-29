import Verification.M0.External
import Verification.M0.Regression.Independent

/-! Construct a DTB without splicing an existing board file. Exercise
relocated tables, an initial NOP, two trailing CPU-list NOPs, a deeply nested
peripheral, a reordered memory node, two different non-CPU name paths and a CPU with no status property.
The input language and machine-code checks both see the encoded bytes. -/
namespace M0.ArbitraryChecks
open Lean MachCSL M0.Runtime M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "independent_fdt%" : term =>
  return fileExpr (MachCSL.Binary.File.pack (Independent.encode 40 false none))

def tree : File := independent_fdt%

example : Runtime.discover tree = some ⟨⟨0x80000000,0x08000000⟩,[0]⟩ := by kernel_rfl

private theorem empty : VerifiedLayouts image [] := by simp [VerifiedLayouts]

verify_input tree using [] empty as independent

example : independentPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl

end M0.ArbitraryChecks
